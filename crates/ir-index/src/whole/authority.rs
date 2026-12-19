//! Validated SCC membership, address lookup, and build-wide component flags.
use super::{Address, BTreeMap};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct ComponentId(u32);

impl ComponentId {
    pub(super) fn index(self) -> usize { self.0 as usize }
}

#[derive(Clone, Copy)]
pub(super) struct ComponentFlags {
    pub(super) static_only: bool,
    pub(super) declared_dependency: bool,
}

pub(super) struct ComponentDirectory {
    components: Vec<Vec<usize>>,
    by_function: Vec<ComponentId>,
    flags: Vec<ComponentFlags>,
    indices: BTreeMap<Address, usize>,
    has_static_only: bool,
}

impl ComponentDirectory {
    pub(super) fn new(components: Vec<Vec<usize>>, function_count: usize, indices: BTreeMap<Address, usize>) -> Result<Self, String> {
        let count = u32::try_from(components.len()).map_err(|_| "too many SCCs for component IDs")?;
        // Valid IDs are strictly below count, leaving one sentinel during validation.
        let missing = ComponentId(u32::MAX);
        let mut by_function = vec![missing; function_count];
        for (id, members) in (0..count).zip(&components) {
            for &i in members {
                let slot = by_function.get_mut(i).ok_or_else(|| format!("SCC {id} has out-of-bounds function index {i}"))?;
                if *slot != missing {
                    return Err(format!("function index {i} belongs to more than one SCC member slot"));
                }
                *slot = ComponentId(id);
            }
        }
        if let Some(i) = by_function.iter().position(|&id| id == missing) {
            return Err(format!("function index {i} is missing from the SCC partition"));
        }
        // BTreeMap already guarantees unique address keys.
        if let Some((addr, i)) = indices.iter().find(|&(_, &i)| i >= function_count) {
            return Err(format!("address {addr:?} has out-of-bounds function index {i}"));
        }
        let flags = vec![ComponentFlags { static_only: false, declared_dependency: false }; components.len()];
        Ok(Self { components, by_function, flags, indices, has_static_only: false })
    }

    pub(super) fn components(&self) -> &[Vec<usize>] { &self.components }

    pub(super) fn indices(&self) -> &BTreeMap<Address, usize> { &self.indices }

    pub(super) fn component_id(&self, index: usize) -> ComponentId {
        assert!(index < self.components.len(), "out-of-bounds component index {index}");
        ComponentId(index as u32)
    }

    pub(super) fn component_of(&self, function_idx: usize) -> Option<ComponentId> {
        self.by_function.get(function_idx).copied()
    }

    pub(super) fn component_of_addr(&self, addr: Address) -> Option<ComponentId> {
        self.function_index(addr).map(|i| self.by_function[i])
    }

    pub(super) fn function_index(&self, addr: Address) -> Option<usize> {
        self.indices.get(&addr).copied()
    }

    // The specialization planner takes a raw index slice for its reverse map.
    pub(super) fn component_indices(&self) -> Vec<usize> {
        self.by_function.iter().map(|id| id.index()).collect()
    }

    pub(super) fn has_static_only(&self) -> bool { self.has_static_only }

    pub(super) fn static_only(&self, id: ComponentId) -> Option<bool> {
        self.has_static_only.then_some(self.flags[id.index()].static_only)
    }

    pub(super) fn is_numeric_safe(&self, id: ComponentId) -> bool {
        self.static_only(id) != Some(true)
    }

    pub(super) fn is_declared_dependency(&self, id: ComponentId) -> bool {
        self.flags[id.index()].declared_dependency
    }

    pub(super) fn set_static_only(&mut self, values: Vec<bool>) -> Result<(), String> {
        self.check_flag_count("static-only", values.len())?;
        for (i, value) in values.into_iter().enumerate() {
            self.set_component_static_only(self.component_id(i), value);
        }
        self.has_static_only = true;
        Ok(())
    }

    pub(super) fn set_declared_dependencies(&mut self, values: Vec<bool>) -> Result<(), String> {
        self.check_flag_count("declared dependency", values.len())?;
        for (i, value) in values.into_iter().enumerate() {
            self.set_component_declared_dependency(self.component_id(i), value);
        }
        Ok(())
    }

    fn check_flag_count(&self, kind: &str, count: usize) -> Result<(), String> {
        let expected = self.components.len();
        if count != expected {
            return Err(format!("expected {expected} {kind} flags, got {count}"));
        }
        Ok(())
    }

    pub(super) fn set_component_static_only(&mut self, id: ComponentId, value: bool) {
        self.flags[id.index()].static_only = value;
        self.has_static_only = true;
    }

    pub(super) fn set_component_declared_dependency(&mut self, id: ComponentId, value: bool) {
        self.flags[id.index()].declared_dependency = value;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_missing_function() {
        assert!(ComponentDirectory::new(vec![vec![0]], 2, BTreeMap::new()).is_err());
    }

    #[test]
    fn rejects_duplicate_function() {
        assert!(ComponentDirectory::new(vec![vec![0, 1], vec![0]], 2, BTreeMap::new()).is_err());
    }

    #[test]
    fn rejects_out_of_bounds_member() {
        assert!(ComponentDirectory::new(vec![vec![0, 1]], 1, BTreeMap::new()).is_err());
    }

    #[test]
    fn rejects_out_of_bounds_address_index() {
        let addr = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
        assert!(ComponentDirectory::new(vec![vec![0]], 1, BTreeMap::from([(addr, 1)])).is_err());
    }

    #[test]
    fn wrong_flag_lengths_leave_previous_values_intact() -> Result<(), String> {
        let mut directory = ComponentDirectory::new(vec![vec![1], vec![0]], 2, BTreeMap::new())?;
        directory.set_static_only(vec![true, false])?;
        directory.set_declared_dependencies(vec![false, true])?;
        assert!(directory.set_static_only(vec![false]).is_err());
        assert!(directory.set_declared_dependencies(vec![true, false, false]).is_err());
        let first = directory.component_of(1).expect("function 1 is in the first component");
        let second = directory.component_of(0).expect("function 0 is in the second component");
        assert!(!directory.is_numeric_safe(first));
        assert!(directory.is_numeric_safe(second));
        assert!(!directory.is_declared_dependency(first));
        assert!(directory.is_declared_dependency(second));
        Ok(())
    }

    #[test]
    fn uncomputed_static_only_is_distinct_from_computed_flags() -> Result<(), String> {
        let addr = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
        let mut directory = ComponentDirectory::new(vec![vec![0]], 1, BTreeMap::from([(addr, 0)]))?;
        let id = directory.component_of_addr(addr).expect("address belongs to the catalog");
        assert!(!directory.has_static_only());
        assert_eq!(directory.static_only(id), None);
        assert!(directory.is_numeric_safe(id));
        directory.set_static_only(vec![false])?;
        assert!(directory.has_static_only());
        assert_eq!(directory.static_only(id), Some(false));
        assert!(directory.is_numeric_safe(id));
        directory.set_component_static_only(id, true);
        assert_eq!(directory.static_only(id), Some(true));
        assert!(!directory.is_numeric_safe(id));
        Ok(())
    }
}
