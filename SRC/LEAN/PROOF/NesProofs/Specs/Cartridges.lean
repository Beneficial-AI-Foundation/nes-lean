import PROOF.NesProofs.Bus.RomImmutable
import PROOF.NesProofs.Cart.Banks
import PROOF.NesProofs.Cart.Load
import PROOF.NesProofs.Cart.Layouts
import PROOF.NesProofs.Specs.SecondaryCartridgeBus
import PROOF.NesProofs.Specs.SecondaryFrameRunner
import PROOF.NesProofs.Specs.SecondaryInterruptWiring
import PROOF.NesProofs.Cart.MMC1
import PROOF.NesProofs.Cart.MMC3
import SPEC.NesSpec.SPECS_FOR_HUMANS.Correctness.Cartridges

/-! Proofs of the specs: each restates the theorem(s) that prove it. -/

namespace NesProofs

theorem valid_files_load : NesSpec.valid_files_load := @Nes.Cart.valid_files_load

theorem cartridge_reads_return_original_bytes : NesSpec.cartridge_reads_return_original_bytes := by
  unfold NesSpec.cartridge_reads_return_original_bytes
  exact ⟨@Nes.Cart.Cart.run_cpuRead_prg_nrom,
    @Nes.Cart.Cart.run_ppuRead_chr_nrom,
    @Nes.Cart.Cart.run_cpuRead_prg,
    @Nes.Cart.Cart.run_ppuRead_chr,
    @Nes.Cart.Nrom.prgOffset_16k_mirror,
    @Nes.Cart.Cnrom.chrOffset_banked,
    @Nes.Cart.Cnrom.chrOffset_wrap,
    cart_bus, T_SYS_4_step_cpu, runFrame_steps,
    @Nes.Cart.Nrom.nrom_prg_linear,
    @Nes.Cart.Mmc3.prgOffset_fixed_last,
    @Nes.Cart.Uxrom.uxrom_prg_banks,
    @Nes.Cart.Uxrom.uxrom_bank_select,
    @Nes.Cart.Axrom.axrom_prg_banks,
    @Nes.Cart.Axrom.axrom_bank_select,
    @Nes.Cart.Mmc1.mmc1_prg_32k,
    @Nes.Cart.Mmc1.mmc1_prg_first_fixed,
    @Nes.Cart.Mmc1.mmc1_prg_last_fixed⟩

theorem mmc1_loads_registers_one_bit_per_write : NesSpec.mmc1_loads_registers_one_bit_per_write := by
  unfold NesSpec.mmc1_loads_registers_one_bit_per_write
  exact ⟨@Nes.Cart.Mmc1.T_CART_3_commit,
    @Nes.Cart.Mmc1.T_CART_3_reset,
    @Nes.Cart.Mmc1.T_CART_3_commit_frame,
    @Nes.Cart.Mmc1.T_CART_3_reset_frame,
    ⟨@Nes.Cart.Mmc1.regWriteAt_eq_regWrite, @Nes.Cart.Mmc1.regWriteAt_consecutive⟩⟩

theorem mmc3_line_counter_follows_sharp_revision : NesSpec.mmc3_line_counter_follows_sharp_revision := by
  unfold NesSpec.mmc3_line_counter_follows_sharp_revision
  exact ⟨@Nes.Cart.Mmc3.T_CART_4_fires,
    @Nes.Cart.Mmc3.T_CART_4_reload,
    @Nes.Cart.Mmc3.T_CART_4_decrement,
    @Nes.Cart.Mmc3.T_CART_4_filter,
    @Nes.Cart.Mmc3.T_CART_4_high,
    @Nes.Cart.Mmc3.T_CART_4_low,
    @Nes.Cart.Mmc3.T_CART_4_disable,
    @Nes.Cart.Mmc3.T_CART_4_disabled_no_irq,
    @Nes.Cart.Mmc3.T_CART_4_c001,
    rfl,
    @Nes.Cart.Mmc3.FullState.T_CART_4_reload,
    @Nes.Cart.Mmc3.FullState.T_CART_4_decrement,
    @Nes.Cart.Mmc3.FullState.T_CART_4_filter,
    @Nes.Cart.Mmc3.FullState.T_CART_4_enable,
    @Nes.Cart.Mmc3.FullState.T_CART_4_latch⟩

end NesProofs
