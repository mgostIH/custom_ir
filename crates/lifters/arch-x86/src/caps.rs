//! Exact feature-bearing encodings modeled in long mode. The decoder distinguishes
//! register and memory broadcasts, and VEX specifies neither an ISA level nor a
//! state requirement by itself. Keep this independent of the instruction emitters:
//! the test below checks both directions against real decoded instructions.
use crate::feature::FeatureReq;
use iced_x86::{Code, EncodingKind};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Length {
    ByCode,
    ScalarVex,
}

/// iced discards VEX.L on LIG forms. Intel warns that L=1 can be
/// unpredictable even for instructions listed as LIG (e.g. VADDSD).
/// Only prove canonical scalar forms. WIG really is ignored; the decoder
/// distinguishes W0/W1 and the two lengths of opcode 77 (VZEROUPPER/ALL).
pub(super) fn requirement(code: Code, mut bytes: &[u8]) -> Option<FeatureReq> {
    let (feature, length) = capability(code)?;
    if code.encoding() == EncodingKind::VEX {
        // Only segment and address-size overrides may precede VEX. In
        // particular a later override can hide a preceding REX from iced.
        while let [0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0x67, rest @ ..] = bytes {
            bytes = rest;
        }
        let ([0xc5, flags, ..] | [0xc4, _, flags, ..]) = bytes else {
            return None;
        };
        if length == Length::ScalarVex && flags & 4 != 0 {
            return None;
        }
    }
    Some(feature)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only these exact iced_x86::Code values have modeled feature guards"
)]
const fn capability(code: Code) -> Option<(FeatureReq, Length)> {
    use Length::{ByCode, ScalarVex};
    Some(match code {
        Code::Haddpd_xmm_xmmm128
        | Code::Haddps_xmm_xmmm128
        | Code::Hsubpd_xmm_xmmm128
        | Code::Hsubps_xmm_xmmm128
        | Code::Lddqu_xmm_m128
        | Code::Movddup_xmm_xmmm64
        | Code::Movshdup_xmm_xmmm128
        | Code::Movsldup_xmm_xmmm128 => (FeatureReq::Sse3, ByCode),

        Code::Pclmulqdq_xmm_xmmm128_imm8 => (FeatureReq::Pclmulqdq, ByCode),

        Code::Pabsb_xmm_xmmm128
        | Code::Pabsd_xmm_xmmm128
        | Code::Pabsw_xmm_xmmm128
        | Code::Palignr_xmm_xmmm128_imm8
        | Code::Phaddd_xmm_xmmm128
        | Code::Phaddw_xmm_xmmm128
        | Code::Phsubd_xmm_xmmm128
        | Code::Phsubw_xmm_xmmm128
        | Code::Pmaddubsw_xmm_xmmm128
        | Code::Pmulhrsw_xmm_xmmm128
        | Code::Pshufb_xmm_xmmm128
        | Code::Psignb_xmm_xmmm128
        | Code::Psignd_xmm_xmmm128
        | Code::Psignw_xmm_xmmm128 => (FeatureReq::Ssse3, ByCode),

        Code::Blendpd_xmm_xmmm128_imm8
        | Code::Blendps_xmm_xmmm128_imm8
        | Code::Blendvpd_xmm_xmmm128
        | Code::Blendvps_xmm_xmmm128
        | Code::Packusdw_xmm_xmmm128
        | Code::Pblendvb_xmm_xmmm128
        | Code::Pblendw_xmm_xmmm128_imm8
        | Code::Pcmpeqq_xmm_xmmm128
        | Code::Pextrb_r32m8_xmm_imm8
        | Code::Pextrb_r64m8_xmm_imm8
        | Code::Pextrd_rm32_xmm_imm8
        | Code::Pextrq_rm64_xmm_imm8
        | Code::Pextrw_r32m16_xmm_imm8
        | Code::Pextrw_r64m16_xmm_imm8
        | Code::Pinsrb_xmm_r32m8_imm8
        | Code::Pinsrb_xmm_r64m8_imm8
        | Code::Pinsrd_xmm_rm32_imm8
        | Code::Pinsrq_xmm_rm64_imm8
        | Code::Pmaxsb_xmm_xmmm128
        | Code::Pmaxsd_xmm_xmmm128
        | Code::Pmaxud_xmm_xmmm128
        | Code::Pmaxuw_xmm_xmmm128
        | Code::Pminsb_xmm_xmmm128
        | Code::Pminsd_xmm_xmmm128
        | Code::Pminud_xmm_xmmm128
        | Code::Pminuw_xmm_xmmm128
        | Code::Pmovsxbd_xmm_xmmm32
        | Code::Pmovsxbq_xmm_xmmm16
        | Code::Pmovsxbw_xmm_xmmm64
        | Code::Pmovsxdq_xmm_xmmm64
        | Code::Pmovsxwd_xmm_xmmm64
        | Code::Pmovsxwq_xmm_xmmm32
        | Code::Pmovzxbd_xmm_xmmm32
        | Code::Pmovzxbq_xmm_xmmm16
        | Code::Pmovzxbw_xmm_xmmm64
        | Code::Pmovzxdq_xmm_xmmm64
        | Code::Pmovzxwd_xmm_xmmm64
        | Code::Pmovzxwq_xmm_xmmm32
        | Code::Pmuldq_xmm_xmmm128
        | Code::Pmulld_xmm_xmmm128
        | Code::Ptest_xmm_xmmm128
        | Code::Roundpd_xmm_xmmm128_imm8
        | Code::Roundps_xmm_xmmm128_imm8
        | Code::Roundsd_xmm_xmmm64_imm8
        | Code::Roundss_xmm_xmmm32_imm8 => (FeatureReq::Sse4_1, ByCode),

        Code::Crc32_r32_rm16
        | Code::Crc32_r32_rm32
        | Code::Crc32_r32_rm8
        | Code::Crc32_r64_rm64
        | Code::Crc32_r64_rm8
        | Code::Pcmpgtq_xmm_xmmm128 => (FeatureReq::Sse4_2, ByCode),

        Code::Popcnt_r16_rm16
        | Code::Popcnt_r32_rm32
        | Code::Popcnt_r64_rm64 => (FeatureReq::Popcnt, ByCode),

        Code::Tzcnt_r16_rm16
        | Code::Tzcnt_r32_rm32
        | Code::Tzcnt_r64_rm64
        | Code::VEX_Andn_r32_r32_rm32
        | Code::VEX_Andn_r64_r64_rm64
        | Code::VEX_Bextr_r32_rm32_r32
        | Code::VEX_Bextr_r64_rm64_r64
        | Code::VEX_Blsi_r32_rm32
        | Code::VEX_Blsi_r64_rm64
        | Code::VEX_Blsmsk_r32_rm32
        | Code::VEX_Blsmsk_r64_rm64
        | Code::VEX_Blsr_r32_rm32
        | Code::VEX_Blsr_r64_rm64 => (FeatureReq::Bmi1, ByCode),

        Code::VEX_Bzhi_r32_rm32_r32
        | Code::VEX_Bzhi_r64_rm64_r64
        | Code::VEX_Mulx_r32_r32_rm32
        | Code::VEX_Mulx_r64_r64_rm64
        | Code::VEX_Pdep_r32_r32_rm32
        | Code::VEX_Pdep_r64_r64_rm64
        | Code::VEX_Pext_r32_r32_rm32
        | Code::VEX_Pext_r64_r64_rm64
        | Code::VEX_Rorx_r32_rm32_imm8
        | Code::VEX_Rorx_r64_rm64_imm8
        | Code::VEX_Sarx_r32_rm32_r32
        | Code::VEX_Sarx_r64_rm64_r64
        | Code::VEX_Shlx_r32_rm32_r32
        | Code::VEX_Shlx_r64_rm64_r64
        | Code::VEX_Shrx_r32_rm32_r32
        | Code::VEX_Shrx_r64_rm64_r64 => (FeatureReq::Bmi2, ByCode),

        Code::VEX_Vaddsd_xmm_xmm_xmmm64
        | Code::VEX_Vaddss_xmm_xmm_xmmm32
        | Code::VEX_Vcmpsd_xmm_xmm_xmmm64_imm8
        | Code::VEX_Vcmpss_xmm_xmm_xmmm32_imm8
        | Code::VEX_Vcomisd_xmm_xmmm64
        | Code::VEX_Vcomiss_xmm_xmmm32
        | Code::VEX_Vcvtsd2si_r32_xmmm64
        | Code::VEX_Vcvtsd2si_r64_xmmm64
        | Code::VEX_Vcvtsd2ss_xmm_xmm_xmmm64
        | Code::VEX_Vcvtsi2sd_xmm_xmm_rm32
        | Code::VEX_Vcvtsi2sd_xmm_xmm_rm64
        | Code::VEX_Vcvtsi2ss_xmm_xmm_rm32
        | Code::VEX_Vcvtsi2ss_xmm_xmm_rm64
        | Code::VEX_Vcvtss2sd_xmm_xmm_xmmm32
        | Code::VEX_Vcvtss2si_r32_xmmm32
        | Code::VEX_Vcvtss2si_r64_xmmm32
        | Code::VEX_Vcvttsd2si_r32_xmmm64
        | Code::VEX_Vcvttsd2si_r64_xmmm64
        | Code::VEX_Vcvttss2si_r32_xmmm32
        | Code::VEX_Vcvttss2si_r64_xmmm32
        | Code::VEX_Vdivsd_xmm_xmm_xmmm64
        | Code::VEX_Vdivss_xmm_xmm_xmmm32
        | Code::VEX_Vmaxsd_xmm_xmm_xmmm64
        | Code::VEX_Vmaxss_xmm_xmm_xmmm32
        | Code::VEX_Vminsd_xmm_xmm_xmmm64
        | Code::VEX_Vminss_xmm_xmm_xmmm32
        | Code::VEX_Vmovsd_m64_xmm
        | Code::VEX_Vmovsd_xmm_m64
        | Code::VEX_Vmovsd_xmm_xmm_xmm
        | Code::VEX_Vmovsd_xmm_xmm_xmm_0F11
        | Code::VEX_Vmovss_m32_xmm
        | Code::VEX_Vmovss_xmm_m32
        | Code::VEX_Vmovss_xmm_xmm_xmm
        | Code::VEX_Vmovss_xmm_xmm_xmm_0F11
        | Code::VEX_Vmulsd_xmm_xmm_xmmm64
        | Code::VEX_Vmulss_xmm_xmm_xmmm32
        | Code::VEX_Vroundsd_xmm_xmm_xmmm64_imm8
        | Code::VEX_Vroundss_xmm_xmm_xmmm32_imm8
        | Code::VEX_Vsqrtsd_xmm_xmm_xmmm64
        | Code::VEX_Vsqrtss_xmm_xmm_xmmm32
        | Code::VEX_Vsubsd_xmm_xmm_xmmm64
        | Code::VEX_Vsubss_xmm_xmm_xmmm32
        | Code::VEX_Vucomisd_xmm_xmmm64
        | Code::VEX_Vucomiss_xmm_xmmm32 => (FeatureReq::Avx, ScalarVex),

        Code::VEX_Vaddpd_xmm_xmm_xmmm128
        | Code::VEX_Vaddpd_ymm_ymm_ymmm256
        | Code::VEX_Vaddps_xmm_xmm_xmmm128
        | Code::VEX_Vaddps_ymm_ymm_ymmm256
        | Code::VEX_Vandnpd_xmm_xmm_xmmm128
        | Code::VEX_Vandnpd_ymm_ymm_ymmm256
        | Code::VEX_Vandnps_xmm_xmm_xmmm128
        | Code::VEX_Vandnps_ymm_ymm_ymmm256
        | Code::VEX_Vandpd_xmm_xmm_xmmm128
        | Code::VEX_Vandpd_ymm_ymm_ymmm256
        | Code::VEX_Vandps_xmm_xmm_xmmm128
        | Code::VEX_Vandps_ymm_ymm_ymmm256
        | Code::VEX_Vblendpd_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vblendpd_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vblendps_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vblendps_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vblendvpd_xmm_xmm_xmmm128_xmm
        | Code::VEX_Vblendvpd_ymm_ymm_ymmm256_ymm
        | Code::VEX_Vblendvps_xmm_xmm_xmmm128_xmm
        | Code::VEX_Vblendvps_ymm_ymm_ymmm256_ymm
        | Code::VEX_Vbroadcastf128_ymm_m128
        | Code::VEX_Vbroadcastsd_ymm_m64
        | Code::VEX_Vbroadcastss_xmm_m32
        | Code::VEX_Vbroadcastss_ymm_m32
        | Code::VEX_Vcmppd_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vcmppd_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vcmpps_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vcmpps_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vcvtdq2pd_xmm_xmmm64
        | Code::VEX_Vcvtdq2pd_ymm_xmmm128
        | Code::VEX_Vcvtdq2ps_xmm_xmmm128
        | Code::VEX_Vcvtdq2ps_ymm_ymmm256
        | Code::VEX_Vcvtpd2dq_xmm_xmmm128
        | Code::VEX_Vcvtpd2dq_xmm_ymmm256
        | Code::VEX_Vcvtpd2ps_xmm_xmmm128
        | Code::VEX_Vcvtpd2ps_xmm_ymmm256
        | Code::VEX_Vcvtps2dq_xmm_xmmm128
        | Code::VEX_Vcvtps2dq_ymm_ymmm256
        | Code::VEX_Vcvtps2pd_xmm_xmmm64
        | Code::VEX_Vcvtps2pd_ymm_xmmm128
        | Code::VEX_Vcvttpd2dq_xmm_xmmm128
        | Code::VEX_Vcvttpd2dq_xmm_ymmm256
        | Code::VEX_Vcvttps2dq_xmm_xmmm128
        | Code::VEX_Vcvttps2dq_ymm_ymmm256
        | Code::VEX_Vdivpd_xmm_xmm_xmmm128
        | Code::VEX_Vdivpd_ymm_ymm_ymmm256
        | Code::VEX_Vdivps_xmm_xmm_xmmm128
        | Code::VEX_Vdivps_ymm_ymm_ymmm256
        | Code::VEX_Vextractf128_xmmm128_ymm_imm8
        | Code::VEX_Vhaddpd_xmm_xmm_xmmm128
        | Code::VEX_Vhaddpd_ymm_ymm_ymmm256
        | Code::VEX_Vhaddps_xmm_xmm_xmmm128
        | Code::VEX_Vhaddps_ymm_ymm_ymmm256
        | Code::VEX_Vhsubpd_xmm_xmm_xmmm128
        | Code::VEX_Vhsubpd_ymm_ymm_ymmm256
        | Code::VEX_Vhsubps_xmm_xmm_xmmm128
        | Code::VEX_Vhsubps_ymm_ymm_ymmm256
        | Code::VEX_Vinsertf128_ymm_ymm_xmmm128_imm8
        | Code::VEX_Vlddqu_xmm_m128
        | Code::VEX_Vlddqu_ymm_m256
        | Code::VEX_Vmaxpd_xmm_xmm_xmmm128
        | Code::VEX_Vmaxpd_ymm_ymm_ymmm256
        | Code::VEX_Vmaxps_xmm_xmm_xmmm128
        | Code::VEX_Vmaxps_ymm_ymm_ymmm256
        | Code::VEX_Vminpd_xmm_xmm_xmmm128
        | Code::VEX_Vminpd_ymm_ymm_ymmm256
        | Code::VEX_Vminps_xmm_xmm_xmmm128
        | Code::VEX_Vminps_ymm_ymm_ymmm256
        | Code::VEX_Vmovapd_xmm_xmmm128
        | Code::VEX_Vmovapd_xmmm128_xmm
        | Code::VEX_Vmovapd_ymm_ymmm256
        | Code::VEX_Vmovapd_ymmm256_ymm
        | Code::VEX_Vmovaps_xmm_xmmm128
        | Code::VEX_Vmovaps_xmmm128_xmm
        | Code::VEX_Vmovaps_ymm_ymmm256
        | Code::VEX_Vmovaps_ymmm256_ymm
        | Code::VEX_Vmovd_rm32_xmm
        | Code::VEX_Vmovd_xmm_rm32
        | Code::VEX_Vmovddup_xmm_xmmm64
        | Code::VEX_Vmovddup_ymm_ymmm256
        | Code::VEX_Vmovdqa_xmm_xmmm128
        | Code::VEX_Vmovdqa_xmmm128_xmm
        | Code::VEX_Vmovdqa_ymm_ymmm256
        | Code::VEX_Vmovdqa_ymmm256_ymm
        | Code::VEX_Vmovdqu_xmm_xmmm128
        | Code::VEX_Vmovdqu_xmmm128_xmm
        | Code::VEX_Vmovdqu_ymm_ymmm256
        | Code::VEX_Vmovdqu_ymmm256_ymm
        | Code::VEX_Vmovhlps_xmm_xmm_xmm
        | Code::VEX_Vmovhpd_m64_xmm
        | Code::VEX_Vmovhpd_xmm_xmm_m64
        | Code::VEX_Vmovhps_m64_xmm
        | Code::VEX_Vmovhps_xmm_xmm_m64
        | Code::VEX_Vmovlhps_xmm_xmm_xmm
        | Code::VEX_Vmovlpd_m64_xmm
        | Code::VEX_Vmovlpd_xmm_xmm_m64
        | Code::VEX_Vmovlps_m64_xmm
        | Code::VEX_Vmovlps_xmm_xmm_m64
        | Code::VEX_Vmovmskpd_r32_xmm
        | Code::VEX_Vmovmskpd_r32_ymm
        | Code::VEX_Vmovmskpd_r64_xmm
        | Code::VEX_Vmovmskpd_r64_ymm
        | Code::VEX_Vmovmskps_r32_xmm
        | Code::VEX_Vmovmskps_r32_ymm
        | Code::VEX_Vmovmskps_r64_xmm
        | Code::VEX_Vmovmskps_r64_ymm
        | Code::VEX_Vmovntdq_m128_xmm
        | Code::VEX_Vmovntdq_m256_ymm
        | Code::VEX_Vmovntdqa_xmm_m128
        | Code::VEX_Vmovntpd_m128_xmm
        | Code::VEX_Vmovntpd_m256_ymm
        | Code::VEX_Vmovntps_m128_xmm
        | Code::VEX_Vmovntps_m256_ymm
        | Code::VEX_Vmovq_rm64_xmm
        | Code::VEX_Vmovq_xmm_rm64
        | Code::VEX_Vmovq_xmm_xmmm64
        | Code::VEX_Vmovq_xmmm64_xmm
        | Code::VEX_Vmovshdup_xmm_xmmm128
        | Code::VEX_Vmovshdup_ymm_ymmm256
        | Code::VEX_Vmovsldup_xmm_xmmm128
        | Code::VEX_Vmovsldup_ymm_ymmm256
        | Code::VEX_Vmovupd_xmm_xmmm128
        | Code::VEX_Vmovupd_xmmm128_xmm
        | Code::VEX_Vmovupd_ymm_ymmm256
        | Code::VEX_Vmovupd_ymmm256_ymm
        | Code::VEX_Vmovups_xmm_xmmm128
        | Code::VEX_Vmovups_xmmm128_xmm
        | Code::VEX_Vmovups_ymm_ymmm256
        | Code::VEX_Vmovups_ymmm256_ymm
        | Code::VEX_Vmulpd_xmm_xmm_xmmm128
        | Code::VEX_Vmulpd_ymm_ymm_ymmm256
        | Code::VEX_Vmulps_xmm_xmm_xmmm128
        | Code::VEX_Vmulps_ymm_ymm_ymmm256
        | Code::VEX_Vorpd_xmm_xmm_xmmm128
        | Code::VEX_Vorpd_ymm_ymm_ymmm256
        | Code::VEX_Vorps_xmm_xmm_xmmm128
        | Code::VEX_Vorps_ymm_ymm_ymmm256
        | Code::VEX_Vpabsb_xmm_xmmm128
        | Code::VEX_Vpabsd_xmm_xmmm128
        | Code::VEX_Vpabsw_xmm_xmmm128
        | Code::VEX_Vpackssdw_xmm_xmm_xmmm128
        | Code::VEX_Vpacksswb_xmm_xmm_xmmm128
        | Code::VEX_Vpackusdw_xmm_xmm_xmmm128
        | Code::VEX_Vpackuswb_xmm_xmm_xmmm128
        | Code::VEX_Vpaddb_xmm_xmm_xmmm128
        | Code::VEX_Vpaddd_xmm_xmm_xmmm128
        | Code::VEX_Vpaddq_xmm_xmm_xmmm128
        | Code::VEX_Vpaddsb_xmm_xmm_xmmm128
        | Code::VEX_Vpaddsw_xmm_xmm_xmmm128
        | Code::VEX_Vpaddusb_xmm_xmm_xmmm128
        | Code::VEX_Vpaddusw_xmm_xmm_xmmm128
        | Code::VEX_Vpaddw_xmm_xmm_xmmm128
        | Code::VEX_Vpalignr_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vpand_xmm_xmm_xmmm128
        | Code::VEX_Vpandn_xmm_xmm_xmmm128
        | Code::VEX_Vpavgb_xmm_xmm_xmmm128
        | Code::VEX_Vpavgw_xmm_xmm_xmmm128
        | Code::VEX_Vpblendvb_xmm_xmm_xmmm128_xmm
        | Code::VEX_Vpblendw_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vpcmpeqb_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpeqd_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpeqq_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpeqw_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpgtb_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpgtd_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpgtq_xmm_xmm_xmmm128
        | Code::VEX_Vpcmpgtw_xmm_xmm_xmmm128
        | Code::VEX_Vperm2f128_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vpermilpd_xmm_xmm_xmmm128
        | Code::VEX_Vpermilpd_xmm_xmmm128_imm8
        | Code::VEX_Vpermilpd_ymm_ymm_ymmm256
        | Code::VEX_Vpermilpd_ymm_ymmm256_imm8
        | Code::VEX_Vpermilps_xmm_xmm_xmmm128
        | Code::VEX_Vpermilps_xmm_xmmm128_imm8
        | Code::VEX_Vpermilps_ymm_ymm_ymmm256
        | Code::VEX_Vpermilps_ymm_ymmm256_imm8
        | Code::VEX_Vpextrb_r32m8_xmm_imm8
        | Code::VEX_Vpextrb_r64m8_xmm_imm8
        | Code::VEX_Vpextrd_rm32_xmm_imm8
        | Code::VEX_Vpextrq_rm64_xmm_imm8
        | Code::VEX_Vpextrw_r32_xmm_imm8
        | Code::VEX_Vpextrw_r32m16_xmm_imm8
        | Code::VEX_Vpextrw_r64_xmm_imm8
        | Code::VEX_Vpextrw_r64m16_xmm_imm8
        | Code::VEX_Vphaddd_xmm_xmm_xmmm128
        | Code::VEX_Vphaddw_xmm_xmm_xmmm128
        | Code::VEX_Vphsubd_xmm_xmm_xmmm128
        | Code::VEX_Vphsubw_xmm_xmm_xmmm128
        | Code::VEX_Vpinsrb_xmm_xmm_r32m8_imm8
        | Code::VEX_Vpinsrb_xmm_xmm_r64m8_imm8
        | Code::VEX_Vpinsrd_xmm_xmm_rm32_imm8
        | Code::VEX_Vpinsrq_xmm_xmm_rm64_imm8
        | Code::VEX_Vpinsrw_xmm_xmm_r32m16_imm8
        | Code::VEX_Vpinsrw_xmm_xmm_r64m16_imm8
        | Code::VEX_Vpmaddubsw_xmm_xmm_xmmm128
        | Code::VEX_Vpmaddwd_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxsb_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxsd_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxsw_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxub_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxud_xmm_xmm_xmmm128
        | Code::VEX_Vpmaxuw_xmm_xmm_xmmm128
        | Code::VEX_Vpminsb_xmm_xmm_xmmm128
        | Code::VEX_Vpminsd_xmm_xmm_xmmm128
        | Code::VEX_Vpminsw_xmm_xmm_xmmm128
        | Code::VEX_Vpminub_xmm_xmm_xmmm128
        | Code::VEX_Vpminud_xmm_xmm_xmmm128
        | Code::VEX_Vpminuw_xmm_xmm_xmmm128
        | Code::VEX_Vpmovmskb_r32_xmm
        | Code::VEX_Vpmovmskb_r64_xmm
        | Code::VEX_Vpmovsxbd_xmm_xmmm32
        | Code::VEX_Vpmovsxbq_xmm_xmmm16
        | Code::VEX_Vpmovsxbw_xmm_xmmm64
        | Code::VEX_Vpmovsxdq_xmm_xmmm64
        | Code::VEX_Vpmovsxwd_xmm_xmmm64
        | Code::VEX_Vpmovsxwq_xmm_xmmm32
        | Code::VEX_Vpmovzxbd_xmm_xmmm32
        | Code::VEX_Vpmovzxbq_xmm_xmmm16
        | Code::VEX_Vpmovzxbw_xmm_xmmm64
        | Code::VEX_Vpmovzxdq_xmm_xmmm64
        | Code::VEX_Vpmovzxwd_xmm_xmmm64
        | Code::VEX_Vpmovzxwq_xmm_xmmm32
        | Code::VEX_Vpmuldq_xmm_xmm_xmmm128
        | Code::VEX_Vpmulhrsw_xmm_xmm_xmmm128
        | Code::VEX_Vpmulhuw_xmm_xmm_xmmm128
        | Code::VEX_Vpmulhw_xmm_xmm_xmmm128
        | Code::VEX_Vpmulld_xmm_xmm_xmmm128
        | Code::VEX_Vpmullw_xmm_xmm_xmmm128
        | Code::VEX_Vpmuludq_xmm_xmm_xmmm128
        | Code::VEX_Vpor_xmm_xmm_xmmm128
        | Code::VEX_Vpsadbw_xmm_xmm_xmmm128
        | Code::VEX_Vpshufb_xmm_xmm_xmmm128
        | Code::VEX_Vpshufd_xmm_xmmm128_imm8
        | Code::VEX_Vpshufhw_xmm_xmmm128_imm8
        | Code::VEX_Vpshuflw_xmm_xmmm128_imm8
        | Code::VEX_Vpsignb_xmm_xmm_xmmm128
        | Code::VEX_Vpsignd_xmm_xmm_xmmm128
        | Code::VEX_Vpsignw_xmm_xmm_xmmm128
        | Code::VEX_Vpslld_xmm_xmm_imm8
        | Code::VEX_Vpslld_xmm_xmm_xmmm128
        | Code::VEX_Vpslldq_xmm_xmm_imm8
        | Code::VEX_Vpsllq_xmm_xmm_imm8
        | Code::VEX_Vpsllq_xmm_xmm_xmmm128
        | Code::VEX_Vpsllw_xmm_xmm_imm8
        | Code::VEX_Vpsllw_xmm_xmm_xmmm128
        | Code::VEX_Vpsrad_xmm_xmm_imm8
        | Code::VEX_Vpsrad_xmm_xmm_xmmm128
        | Code::VEX_Vpsraw_xmm_xmm_imm8
        | Code::VEX_Vpsraw_xmm_xmm_xmmm128
        | Code::VEX_Vpsrld_xmm_xmm_imm8
        | Code::VEX_Vpsrld_xmm_xmm_xmmm128
        | Code::VEX_Vpsrldq_xmm_xmm_imm8
        | Code::VEX_Vpsrlq_xmm_xmm_imm8
        | Code::VEX_Vpsrlq_xmm_xmm_xmmm128
        | Code::VEX_Vpsrlw_xmm_xmm_imm8
        | Code::VEX_Vpsrlw_xmm_xmm_xmmm128
        | Code::VEX_Vpsubb_xmm_xmm_xmmm128
        | Code::VEX_Vpsubd_xmm_xmm_xmmm128
        | Code::VEX_Vpsubq_xmm_xmm_xmmm128
        | Code::VEX_Vpsubsb_xmm_xmm_xmmm128
        | Code::VEX_Vpsubsw_xmm_xmm_xmmm128
        | Code::VEX_Vpsubusb_xmm_xmm_xmmm128
        | Code::VEX_Vpsubusw_xmm_xmm_xmmm128
        | Code::VEX_Vpsubw_xmm_xmm_xmmm128
        | Code::VEX_Vptest_xmm_xmmm128
        | Code::VEX_Vptest_ymm_ymmm256
        | Code::VEX_Vpunpckhbw_xmm_xmm_xmmm128
        | Code::VEX_Vpunpckhdq_xmm_xmm_xmmm128
        | Code::VEX_Vpunpckhqdq_xmm_xmm_xmmm128
        | Code::VEX_Vpunpckhwd_xmm_xmm_xmmm128
        | Code::VEX_Vpunpcklbw_xmm_xmm_xmmm128
        | Code::VEX_Vpunpckldq_xmm_xmm_xmmm128
        | Code::VEX_Vpunpcklqdq_xmm_xmm_xmmm128
        | Code::VEX_Vpunpcklwd_xmm_xmm_xmmm128
        | Code::VEX_Vpxor_xmm_xmm_xmmm128
        | Code::VEX_Vroundpd_xmm_xmmm128_imm8
        | Code::VEX_Vroundpd_ymm_ymmm256_imm8
        | Code::VEX_Vroundps_xmm_xmmm128_imm8
        | Code::VEX_Vroundps_ymm_ymmm256_imm8
        | Code::VEX_Vshufpd_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vshufpd_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vshufps_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vshufps_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vsqrtpd_xmm_xmmm128
        | Code::VEX_Vsqrtpd_ymm_ymmm256
        | Code::VEX_Vsqrtps_xmm_xmmm128
        | Code::VEX_Vsqrtps_ymm_ymmm256
        | Code::VEX_Vsubpd_xmm_xmm_xmmm128
        | Code::VEX_Vsubpd_ymm_ymm_ymmm256
        | Code::VEX_Vsubps_xmm_xmm_xmmm128
        | Code::VEX_Vsubps_ymm_ymm_ymmm256
        | Code::VEX_Vtestpd_xmm_xmmm128
        | Code::VEX_Vtestpd_ymm_ymmm256
        | Code::VEX_Vtestps_xmm_xmmm128
        | Code::VEX_Vtestps_ymm_ymmm256
        | Code::VEX_Vunpckhpd_xmm_xmm_xmmm128
        | Code::VEX_Vunpckhpd_ymm_ymm_ymmm256
        | Code::VEX_Vunpckhps_xmm_xmm_xmmm128
        | Code::VEX_Vunpckhps_ymm_ymm_ymmm256
        | Code::VEX_Vunpcklpd_xmm_xmm_xmmm128
        | Code::VEX_Vunpcklpd_ymm_ymm_ymmm256
        | Code::VEX_Vunpcklps_xmm_xmm_xmmm128
        | Code::VEX_Vunpcklps_ymm_ymm_ymmm256
        | Code::VEX_Vxorpd_xmm_xmm_xmmm128
        | Code::VEX_Vxorpd_ymm_ymm_ymmm256
        | Code::VEX_Vxorps_xmm_xmm_xmmm128
        | Code::VEX_Vxorps_ymm_ymm_ymmm256
        | Code::VEX_Vzeroall
        | Code::VEX_Vzeroupper => (FeatureReq::Avx, ByCode),

        Code::VEX_Vfmadd132sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmadd132ss_xmm_xmm_xmmm32
        | Code::VEX_Vfmadd213sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmadd213ss_xmm_xmm_xmmm32
        | Code::VEX_Vfmadd231sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmadd231ss_xmm_xmm_xmmm32
        | Code::VEX_Vfmsub132sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmsub132ss_xmm_xmm_xmmm32
        | Code::VEX_Vfmsub213sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmsub213ss_xmm_xmm_xmmm32
        | Code::VEX_Vfmsub231sd_xmm_xmm_xmmm64
        | Code::VEX_Vfmsub231ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmadd132sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmadd132ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmadd213sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmadd213ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmadd231sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmadd231ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmsub132sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmsub132ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmsub213sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmsub213ss_xmm_xmm_xmmm32
        | Code::VEX_Vfnmsub231sd_xmm_xmm_xmmm64
        | Code::VEX_Vfnmsub231ss_xmm_xmm_xmmm32 => (FeatureReq::Fma, ScalarVex),

        Code::VEX_Vfmadd132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmadd132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmadd213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmadd213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmadd231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmadd231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmadd231ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmaddsub231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmaddsub231ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsub231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsub231ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfmsubadd231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfmsubadd231ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmadd231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmadd231ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub132pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub132pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub132ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub132ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub213pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub213pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub213ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub213ps_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub231pd_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub231pd_ymm_ymm_ymmm256
        | Code::VEX_Vfnmsub231ps_xmm_xmm_xmmm128
        | Code::VEX_Vfnmsub231ps_ymm_ymm_ymmm256 => (FeatureReq::Fma, ByCode),

        Code::VEX_Vbroadcasti128_ymm_m128
        | Code::VEX_Vbroadcastsd_ymm_xmm
        | Code::VEX_Vbroadcastss_xmm_xmm
        | Code::VEX_Vbroadcastss_ymm_xmm
        | Code::VEX_Vextracti128_xmmm128_ymm_imm8
        | Code::VEX_Vinserti128_ymm_ymm_xmmm128_imm8
        | Code::VEX_Vmovntdqa_ymm_m256
        | Code::VEX_Vpabsb_ymm_ymmm256
        | Code::VEX_Vpabsd_ymm_ymmm256
        | Code::VEX_Vpabsw_ymm_ymmm256
        | Code::VEX_Vpackssdw_ymm_ymm_ymmm256
        | Code::VEX_Vpacksswb_ymm_ymm_ymmm256
        | Code::VEX_Vpackusdw_ymm_ymm_ymmm256
        | Code::VEX_Vpackuswb_ymm_ymm_ymmm256
        | Code::VEX_Vpaddb_ymm_ymm_ymmm256
        | Code::VEX_Vpaddd_ymm_ymm_ymmm256
        | Code::VEX_Vpaddq_ymm_ymm_ymmm256
        | Code::VEX_Vpaddsb_ymm_ymm_ymmm256
        | Code::VEX_Vpaddsw_ymm_ymm_ymmm256
        | Code::VEX_Vpaddusb_ymm_ymm_ymmm256
        | Code::VEX_Vpaddusw_ymm_ymm_ymmm256
        | Code::VEX_Vpaddw_ymm_ymm_ymmm256
        | Code::VEX_Vpalignr_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vpand_ymm_ymm_ymmm256
        | Code::VEX_Vpandn_ymm_ymm_ymmm256
        | Code::VEX_Vpavgb_ymm_ymm_ymmm256
        | Code::VEX_Vpavgw_ymm_ymm_ymmm256
        | Code::VEX_Vpblendd_xmm_xmm_xmmm128_imm8
        | Code::VEX_Vpblendd_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vpblendvb_ymm_ymm_ymmm256_ymm
        | Code::VEX_Vpblendw_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vpbroadcastb_xmm_xmmm8
        | Code::VEX_Vpbroadcastb_ymm_xmmm8
        | Code::VEX_Vpbroadcastd_xmm_xmmm32
        | Code::VEX_Vpbroadcastd_ymm_xmmm32
        | Code::VEX_Vpbroadcastq_xmm_xmmm64
        | Code::VEX_Vpbroadcastq_ymm_xmmm64
        | Code::VEX_Vpbroadcastw_xmm_xmmm16
        | Code::VEX_Vpbroadcastw_ymm_xmmm16
        | Code::VEX_Vpcmpeqb_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpeqd_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpeqq_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpeqw_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpgtb_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpgtd_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpgtq_ymm_ymm_ymmm256
        | Code::VEX_Vpcmpgtw_ymm_ymm_ymmm256
        | Code::VEX_Vperm2i128_ymm_ymm_ymmm256_imm8
        | Code::VEX_Vpermd_ymm_ymm_ymmm256
        | Code::VEX_Vpermpd_ymm_ymmm256_imm8
        | Code::VEX_Vpermps_ymm_ymm_ymmm256
        | Code::VEX_Vpermq_ymm_ymmm256_imm8
        | Code::VEX_Vphaddd_ymm_ymm_ymmm256
        | Code::VEX_Vphaddw_ymm_ymm_ymmm256
        | Code::VEX_Vphsubd_ymm_ymm_ymmm256
        | Code::VEX_Vphsubw_ymm_ymm_ymmm256
        | Code::VEX_Vpmaddubsw_ymm_ymm_ymmm256
        | Code::VEX_Vpmaddwd_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxsb_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxsd_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxsw_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxub_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxud_ymm_ymm_ymmm256
        | Code::VEX_Vpmaxuw_ymm_ymm_ymmm256
        | Code::VEX_Vpminsb_ymm_ymm_ymmm256
        | Code::VEX_Vpminsd_ymm_ymm_ymmm256
        | Code::VEX_Vpminsw_ymm_ymm_ymmm256
        | Code::VEX_Vpminub_ymm_ymm_ymmm256
        | Code::VEX_Vpminud_ymm_ymm_ymmm256
        | Code::VEX_Vpminuw_ymm_ymm_ymmm256
        | Code::VEX_Vpmovmskb_r32_ymm
        | Code::VEX_Vpmovmskb_r64_ymm
        | Code::VEX_Vpmovsxbd_ymm_xmmm64
        | Code::VEX_Vpmovsxbq_ymm_xmmm32
        | Code::VEX_Vpmovsxbw_ymm_xmmm128
        | Code::VEX_Vpmovsxdq_ymm_xmmm128
        | Code::VEX_Vpmovsxwd_ymm_xmmm128
        | Code::VEX_Vpmovsxwq_ymm_xmmm64
        | Code::VEX_Vpmovzxbd_ymm_xmmm64
        | Code::VEX_Vpmovzxbq_ymm_xmmm32
        | Code::VEX_Vpmovzxbw_ymm_xmmm128
        | Code::VEX_Vpmovzxdq_ymm_xmmm128
        | Code::VEX_Vpmovzxwd_ymm_xmmm128
        | Code::VEX_Vpmovzxwq_ymm_xmmm64
        | Code::VEX_Vpmuldq_ymm_ymm_ymmm256
        | Code::VEX_Vpmulhrsw_ymm_ymm_ymmm256
        | Code::VEX_Vpmulhuw_ymm_ymm_ymmm256
        | Code::VEX_Vpmulhw_ymm_ymm_ymmm256
        | Code::VEX_Vpmulld_ymm_ymm_ymmm256
        | Code::VEX_Vpmullw_ymm_ymm_ymmm256
        | Code::VEX_Vpmuludq_ymm_ymm_ymmm256
        | Code::VEX_Vpor_ymm_ymm_ymmm256
        | Code::VEX_Vpsadbw_ymm_ymm_ymmm256
        | Code::VEX_Vpshufb_ymm_ymm_ymmm256
        | Code::VEX_Vpshufd_ymm_ymmm256_imm8
        | Code::VEX_Vpshufhw_ymm_ymmm256_imm8
        | Code::VEX_Vpshuflw_ymm_ymmm256_imm8
        | Code::VEX_Vpsignb_ymm_ymm_ymmm256
        | Code::VEX_Vpsignd_ymm_ymm_ymmm256
        | Code::VEX_Vpsignw_ymm_ymm_ymmm256
        | Code::VEX_Vpslld_ymm_ymm_imm8
        | Code::VEX_Vpslld_ymm_ymm_xmmm128
        | Code::VEX_Vpslldq_ymm_ymm_imm8
        | Code::VEX_Vpsllq_ymm_ymm_imm8
        | Code::VEX_Vpsllq_ymm_ymm_xmmm128
        | Code::VEX_Vpsllvd_xmm_xmm_xmmm128
        | Code::VEX_Vpsllvd_ymm_ymm_ymmm256
        | Code::VEX_Vpsllvq_xmm_xmm_xmmm128
        | Code::VEX_Vpsllvq_ymm_ymm_ymmm256
        | Code::VEX_Vpsllw_ymm_ymm_imm8
        | Code::VEX_Vpsllw_ymm_ymm_xmmm128
        | Code::VEX_Vpsrad_ymm_ymm_imm8
        | Code::VEX_Vpsrad_ymm_ymm_xmmm128
        | Code::VEX_Vpsravd_xmm_xmm_xmmm128
        | Code::VEX_Vpsravd_ymm_ymm_ymmm256
        | Code::VEX_Vpsraw_ymm_ymm_imm8
        | Code::VEX_Vpsraw_ymm_ymm_xmmm128
        | Code::VEX_Vpsrld_ymm_ymm_imm8
        | Code::VEX_Vpsrld_ymm_ymm_xmmm128
        | Code::VEX_Vpsrldq_ymm_ymm_imm8
        | Code::VEX_Vpsrlq_ymm_ymm_imm8
        | Code::VEX_Vpsrlq_ymm_ymm_xmmm128
        | Code::VEX_Vpsrlvd_xmm_xmm_xmmm128
        | Code::VEX_Vpsrlvd_ymm_ymm_ymmm256
        | Code::VEX_Vpsrlvq_xmm_xmm_xmmm128
        | Code::VEX_Vpsrlvq_ymm_ymm_ymmm256
        | Code::VEX_Vpsrlw_ymm_ymm_imm8
        | Code::VEX_Vpsrlw_ymm_ymm_xmmm128
        | Code::VEX_Vpsubb_ymm_ymm_ymmm256
        | Code::VEX_Vpsubd_ymm_ymm_ymmm256
        | Code::VEX_Vpsubq_ymm_ymm_ymmm256
        | Code::VEX_Vpsubsb_ymm_ymm_ymmm256
        | Code::VEX_Vpsubsw_ymm_ymm_ymmm256
        | Code::VEX_Vpsubusb_ymm_ymm_ymmm256
        | Code::VEX_Vpsubusw_ymm_ymm_ymmm256
        | Code::VEX_Vpsubw_ymm_ymm_ymmm256
        | Code::VEX_Vpunpckhbw_ymm_ymm_ymmm256
        | Code::VEX_Vpunpckhdq_ymm_ymm_ymmm256
        | Code::VEX_Vpunpckhqdq_ymm_ymm_ymmm256
        | Code::VEX_Vpunpckhwd_ymm_ymm_ymmm256
        | Code::VEX_Vpunpcklbw_ymm_ymm_ymmm256
        | Code::VEX_Vpunpckldq_ymm_ymm_ymmm256
        | Code::VEX_Vpunpcklqdq_ymm_ymm_ymmm256
        | Code::VEX_Vpunpcklwd_ymm_ymm_ymmm256
        | Code::VEX_Vpxor_ymm_ymm_ymmm256 => (FeatureReq::Avx2, ByCode),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        AnalysisView, LONG,
        feature::{FeatureLifter, InstructionClass, TRAP_UNSUPPORTED_FEATURE, classify_bytes},
    };
    use arch_common::{Lifter, Window};
    use iced_x86::{CpuidFeature, Decoder, DecoderOptions, OpKind};
    use ir_core::{ast::{Term, TrapReason}, provenance::Address, verify::verify};
    use std::collections::BTreeSet;

    // No encoder dependency: enumerate 0F, 0F38 and 0F3A maps, including W, L,
    // mandatory prefixes and /digit groups. Try both [rcx] and register operands;
    // a trailing zero supplies imm8. VEX.vvvv=1111 also accepts two-operand forms.
    fn instruction_samples(mut visit: impl FnMut(&[u8; 15])) {
        let mut sweep = |prefix: &[u8]| {
            let mut bytes = [0; 15];
            let n = prefix.len();
            bytes[..n].copy_from_slice(prefix);
            for opcode in 0..=u8::MAX {
                bytes[n] = opcode;
                for group in 0..8 {
                    for operand in [0xc1, 0x01] {
                        bytes[n + 1] = operand | (group << 3);
                        visit(&bytes);
                    }
                }
            }
        };
        for (map, escape) in [(1, &[0x0f][..]), (2, &[0x0f, 0x38]), (3, &[0x0f, 0x3a])] {
            for prefix in [&[][..], &[0x66], &[0xf2], &[0xf3], &[0x66, 0xf2], &[0x66, 0xf3]] {
                for rex in [&[][..], &[0x48]] {
                    sweep(&[prefix, rex, escape].concat());
                }
            }
            for w in [0, 0x80] {
                for l_pp in 0..8 {
                    sweep(&[0xc4, 0xe0 | map, w | 0x78 | l_pp]);
                }
            }
        }
        for l_pp in 0..8 {
            sweep(&[0xc5, 0xf8 | l_pp]);
        }
    }

    #[test]
    fn exact_capabilities_match_iced_and_lossless_lifting_in_both_directions() {
        let address = Address { context: LONG, pc: 0x1000 };
        let mut seen = BTreeSet::new();
        let mut checked = BTreeSet::new();
        instruction_samples(|bytes| {
            let inst = Decoder::with_ip(64, bytes, address.pc, DecoderOptions::NONE).decode();
            let code = inst.code();
            // Never deduplicate C4/C5 or W/L variants just because iced
            // normalized them to the same Code.
            let vex = match bytes[0] {
                0xc4 => Some((2, bytes[2] & 0x84)),
                0xc5 => Some((1, bytes[1] & 4)),
                _ => None,
            };
            if inst.is_invalid() || !seen.insert((code, inst.op_kinds().any(|k| k == OpKind::Memory), vex)) {
                return;
            }
            let expected = match inst.cpuid_features() {
                [CpuidFeature::SSE3] => FeatureReq::Sse3,
                [CpuidFeature::PCLMULQDQ] => FeatureReq::Pclmulqdq,
                [CpuidFeature::SSSE3] => FeatureReq::Ssse3,
                [CpuidFeature::SSE4_1] => FeatureReq::Sse4_1,
                [CpuidFeature::SSE4_2] => FeatureReq::Sse4_2,
                [CpuidFeature::POPCNT] => FeatureReq::Popcnt,
                [CpuidFeature::BMI1] => FeatureReq::Bmi1,
                [CpuidFeature::BMI2] => FeatureReq::Bmi2,
                [CpuidFeature::AVX] => FeatureReq::Avx,
                [CpuidFeature::FMA] => FeatureReq::Fma,
                [CpuidFeature::AVX2] => FeatureReq::Avx2,
                other => {
                    assert!(capability(code).is_none(), "{code:?} needs {other:?}");
                    return;
                }
            };
            let window = Window { address, bytes: &bytes[..inst.len()] };
            let ordinary = AnalysisView::LOSSLESS.lift(window).expect("valid decoded instruction");
            let modeled = !ordinary.function.blocks.iter().any(|b| {
                b.term == Term::TrapExit(TrapReason::Unimplemented)
            });
            assert_eq!(capability(code).map(|c| c.0), modeled.then_some(expected), "{code:?} {inst}");
            let class = classify_bytes(window.bytes, address.pc).expect("valid instruction");
            if !modeled {
                assert!(matches!(class, InstructionClass::UnsupportedFeature { .. }), "{code:?}");
                return;
            }
            let guarded = FeatureLifter::lossless().lift(window).expect("feature lift");
            verify(&guarded.function).unwrap_or_else(|e| panic!("{code:?}: {e:?}"));
            if let Some((pos, flags)) = vex && flags & 4 != 0 {
                let mut short = *bytes;
                short[pos] &= !4;
                // Independent byte-level oracle: L=1 is admissible only when
                // it selects a distinct code (or the only legal length).
                if Decoder::new(64, &short, DecoderOptions::NONE).decode().code() == code {
                    assert!(matches!(class, InstructionClass::UnsupportedFeature { .. }), "{code:?}");
                    assert_eq!(guarded.function.blocks[0].term, Term::TrapExit(TRAP_UNSUPPORTED_FEATURE), "{code:?}");
                    return;
                }
            }
            assert_eq!(class, InstructionClass::Guarded(expected), "{code:?} {:02x?}", window.bytes);
            checked.insert(code);
        });
        for code in Code::values().filter(|&code| capability(code).is_some()) {
            assert!(checked.contains(&code), "no modeled long-mode sample for {code:?}");
        }
    }
}
