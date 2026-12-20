//! Test-only execution of the supplied, unmodified L1. No symbolic lowering,
//! call substitution, implicit RAM initialization or synthetic host answers.
use std::collections::BTreeMap;

use ir_core::{
    ast::{Access, Bits, Endian, Function, RegId},
    provenance::Site,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use ir_sat::{compare::Fault, spec::Store};

#[derive(Default)]
pub enum ImmutableWrite {
    IgnoreCoveredBytes,
    #[default]
    FaultWholeAccess,
}

#[derive(Default)]
pub struct ByteMap {
    pub registers: BTreeMap<RegId, Bits>,
    pub ram: BTreeMap<u64, u8>,
    pub default_byte: Option<u8>,
    pub immutable: BTreeMap<u64, u8>,
    pub policy: ImmutableWrite,
    pub gba: bool,
    pub o32: bool,
    /// Completed CPU stores, not a reconstruction from final RAM.
    pub stores: Vec<Store>,
}

#[derive(Clone)]
pub enum Reply {
    Input {
        site: Site,
        source: u32,
        value: Bits,
    },
    DeviceWrite {
        site: Site,
        port: u32,
        payload: Bits,
        registers: BTreeMap<RegId, Bits>,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub enum Stop {
    Exit(Exit),
    Fault(Fault),
}

impl ByteMap {
    pub fn run(
        &mut self,
        original: &Function,
        args: &[Bits],
        replies: &[Reply],
    ) -> Result<Stop, String> {
        let mut machine = Executable::new(original)?.start(args)?;
        let mut replies = replies.iter();
        for _ in 0..1024 {
            let mut host = Host {
                map: self,
                site: machine.site().ok_or("stopped without an exit")?,
                replies: &mut replies,
                fault: None,
            };
            let stop = match machine.step(&mut host) {
                Ok(Step::Advanced(_)) => continue,
                Ok(Step::Exit(exit)) => Stop::Exit(exit),
                Err(error) => Stop::Fault(host.fault.ok_or(error)?),
            };
            return if replies.len() == 0 {
                Ok(stop)
            } else {
                Err("surplus reply".into())
            };
        }
        Err("oracle step budget exhausted".into())
    }

    pub fn byte(&self, at: u64) -> Result<u8, String> {
        self.immutable
            .get(&at)
            .or_else(|| self.ram.get(&at))
            .copied()
            .or(self.default_byte)
            .ok_or_else(|| format!("missing byte at {at:#x}"))
    }
}

struct Host<'a, 'r> {
    map: &'a mut ByteMap,
    site: Site,
    replies: &'a mut std::slice::Iter<'r, Reply>,
    fault: Option<Fault>,
}

impl Host<'_, '_> {
    fn transfer(
        &mut self,
        address: u64,
        access: Access,
        value: Option<&Bits>,
    ) -> Result<Option<Bits>, String> {
        let n = u64::from(access.width.bits() / 8);
        let physical = if self.map.gba {
            address & !(n - 1)
        } else if self.map.o32 {
            i64::from(address as u32 as i32) as u64
        } else {
            address
        };
        let last = physical.checked_add(n - 1);
        if !address.is_multiple_of(u64::from(access.align))
            || last.is_none_or(|end| {
                value.is_some()
                    && matches!(self.map.policy, ImmutableWrite::FaultWholeAccess)
                    && self.map.immutable.range(physical..=end).next().is_some()
            })
        {
            self.fault = Some(Fault {
                address,
                access,
                write: value.is_some(),
            });
            return Err("memory fault".into());
        }
        let addresses = physical..=last.expect("nonwrapping transfer");
        if let Some(value) = value {
            let mut bytes = value.to_le_bytes();
            if access.endian == Endian::Big {
                bytes.reverse();
            }
            for (at, byte) in addresses.zip(bytes) {
                if !self.map.immutable.contains_key(&at) {
                    self.map.ram.insert(at, byte);
                }
            }
            self.map.stores.push(Store {
                address,
                access,
                value: value.clone(),
            });
            Ok(None)
        } else {
            let bytes = addresses
                .map(|a| self.map.byte(a))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Some(match access.endian {
                Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                Endian::Big => Bits::from_be_bytes(access.width, &bytes),
            }))
        }
    }
}

impl MachineEnv for Host<'_, '_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(at, access) => self.transfer(at, access, None),
            Event::WriteMem(at, access, value) => self.transfer(at, access, Some(value)),
            Event::ReadReg(id, width) => self
                .map
                .registers
                .get(&id)
                .filter(|v| v.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("missing or wrong-width register {id:?}")),
            Event::WriteReg(id, bits) => {
                self.map.registers.insert(id, bits.clone());
                Ok(None)
            }
            Event::ReadInput(id, width) => match self.replies.next() {
                Some(Reply::Input {
                    site,
                    source,
                    value,
                }) if *site == self.site && *source == id && value.width() == width => {
                    Ok(Some(value.clone()))
                }
                _ => Err("missing or incompatible input reply".into()),
            },
            Event::DeviceWrite(id, value) => match self.replies.next() {
                Some(Reply::DeviceWrite {
                    site,
                    port,
                    payload,
                    registers,
                }) if *site == self.site && *port == id && payload == value => {
                    self.map.registers.clone_from(registers);
                    Ok(None)
                }
                _ => Err("missing or incompatible device reply".into()),
            },
            Event::Barrier(_) | Event::DeviceRead(..) | Event::Trap(_) => {
                Err(format!("unsupported {event:?}"))
            }
        }
    }
}
