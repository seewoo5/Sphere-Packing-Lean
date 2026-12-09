/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import SpherePacking.MagicFunction.PolyFourierCoeffBound
public import SpherePacking.MagicFunction.b.Psi
public import SpherePacking.ModularForms.JacobiTheta.MDifferentiable

import Mathlib.NumberTheory.ModularForms.Bounds
import SpherePacking.ModularForms.Delta
import SpherePacking.ModularForms.SlashActionAuxil

/-!
# Bounds for the `ψ` functions

We prove Lemma 7.33 of the blueprint: for `Im z > 1/2`,
`|ψS(z)| ≤ C e^{-π Im z}` and `|ψI(z)|, |ψT(z)| ≤ C e^{2π Im z}`.

Since `ψS = -G_MF / (2Δ)` and `ψI = ψI_num_MF / (2Δ)` with `G_MF`, `ψI_num_MF` modular forms of
level `Γ(2)`, this follows from Lemma 7.6 (`DivDiscBoundOfPolyFourierCoeff`) applied to their
`q`-expansions. The bound for `ψT` then follows from `ψT(z) = ψI(z + 1)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Filter Asymptotics CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm

namespace MagicFunction.PsiBounds

open PolyFourierCoeffBound

/-! ### Lemma 7.6 for modular forms of level `Γ(2)` -/

lemma two_mem_strictPeriods_Gamma_two :
    (2 : ℝ) ∈ ((Γ(2) : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

/-- The `q`-expansion coefficients of `f` in `q = e^{πiz}`, indexed by `ℤ`. -/
noncomputable def coeffℤ {k : ℤ} (f : ModularForm Γ(2) k) (n : ℤ) : ℂ :=
  (qExpansion 2 f).coeff n.toNat

/-- The coefficients grow polynomially (Lemma 6.15). -/
lemma coeffℤ_isBigO {k : ℕ} (f : ModularForm Γ(2) k) :
    coeffℤ f =O[atTop] fun n : ℤ ↦ (n : ℝ) ^ k := by
  have h := ModularFormClass.qExpansion_isBigO (Int.natCast_nonneg k) f
  simp only [strictWidthInfty_Gamma, Nat.cast_ofNat, zpow_natCast] at h
  have htoNat : Tendsto Int.toNat atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨b, by lia⟩
  refine (h.comp_tendsto htoNat).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]

/-- The `q`-expansion of `f`, written with the `fouterm`s of Lemma 7.6. -/
lemma hasSum_fouterm {k : ℤ} (f : ModularForm Γ(2) k) {n₀ : ℕ}
    (hf₀ : ∀ m < n₀, (qExpansion 2 f).coeff m = 0) (z : ℍ) :
    HasSum (fun n : ℕ ↦ fouterm (coeffℤ f) z (n + n₀)) (f z) := by
  have h := (hasSum_nat_add_iff' n₀).2
    (ModularForm.hasSum_qExpansion f two_pos two_mem_strictPeriods_Gamma_two z)
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [hf₀ i (Finset.mem_range.1 hi)], sub_zero] at h
  convert h using 2 with n
  have hn : ((n : ℤ) + n₀).toNat = n + n₀ := by lia
  rw [fouterm, coeffℤ, hn, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- Lemma 7.6 for a modular form of level `Γ(2)` whose `q`-expansion starts at `q ^ n₀`. -/
theorem norm_div_Δ_le {k : ℤ} (hk : 0 ≤ k) (f : ModularForm Γ(2) k) {n₀ : ℕ}
    (hf₀ : ∀ m < n₀, (qExpansion 2 f).coeff m = 0) {z : ℍ} (hz : 1 / 2 < z.im) :
    ‖f z / Δ z‖ ≤ DivDiscBound (coeffℤ f) n₀ * rexp (-π * (n₀ - 2) * z.im) := by
  lift k to ℕ using hk
  simpa using DivDiscBoundOfPolyFourierCoeff z hz (coeffℤ f) n₀ (hasSum_fouterm f hf₀ z).summable
    k (coeffℤ_isBigO f) f fun x ↦ (hasSum_fouterm f hf₀ x).tsum_eq.symm

/-! ### The `q`-expansions of the numerators -/

/-- `H₂ = O(q)`: the constant term of the `q`-expansion of `H₂` vanishes. -/
lemma qExpansion_H₂_coeff_zero : (qExpansion 2 H₂_MF).coeff 0 = 0 := by
  rw [qExpansion_coeff_zero two_pos
    (ModularFormClass.analyticAt_cuspFunction_zero H₂_MF two_pos two_mem_strictPeriods_Gamma_two)
    (SlashInvariantFormClass.periodic_comp_ofComplex H₂_MF two_mem_strictPeriods_Gamma_two)]
  exact IsZeroAtImInfty.valueAtInfty_eq_zero H₂_tendsto_atImInfty

/-- `G = O(q³)`, since `G` is divisible by `H₂³`. -/
lemma qExpansion_G_MF_coeff {m : ℕ} (hm : m < 3) : (qExpansion 2 G_MF).coeff m = 0 := by
  have hΓ := two_mem_strictPeriods_Gamma_two
  have hX : PowerSeries.X ∣ qExpansion 2 H₂_MF :=
    PowerSeries.X_dvd_iff.2 (by simpa using qExpansion_H₂_coeff_zero)
  refine PowerSeries.X_pow_dvd_iff.1 ?_ m hm
  simp only [G_MF, ModularForm.qExpansion_mul two_pos hΓ]
  rw [show (PowerSeries.X : PowerSeries ℂ) ^ 3 = PowerSeries.X * PowerSeries.X * PowerSeries.X by
    ring]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul hX hX) hX) _

/-! ### Lemma 7.33 -/

lemma DivDiscBound_nonneg (c : ℤ → ℂ) (n₀ : ℤ) : 0 ≤ DivDiscBound c n₀ :=
  div_nonneg (by positivity) (tprod_nonneg fun _ ↦ by positivity)

/-- The constant `C` in the bound `|ψS(z)| ≤ C e^{-π Im z}` of Lemma 7.33. -/
noncomputable def ψSBound : ℝ := DivDiscBound (coeffℤ G_MF) 3 / 2

lemma ψSBound_nonneg : 0 ≤ ψSBound := div_nonneg (DivDiscBound_nonneg _ _) zero_le_two

/-- `|ψS(z)| ≤ C e^{-π Im z}` for `Im z > 1/2` (Lemma 7.33). -/
theorem norm_ψS_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψS z‖ ≤ ψSBound * rexp (-π * z.im) := by
  have h := norm_div_Δ_le (by norm_num) G_MF (n₀ := 3) (fun _ ↦ qExpansion_G_MF_coeff) hz
  have : ψS z = -1 / 2 * (G_MF z / Δ z) := by
    simp [ψS_eq_neg_one_half_smul_G_div_disc, mul_div_assoc]
  rw [this, norm_mul, ψSBound]
  norm_num at h ⊢
  linarith

/-- The constant `C` in the bound `|ψI(z)| ≤ C e^{2π Im z}` of Lemma 7.33. -/
noncomputable def ψIBound : ℝ := DivDiscBound (coeffℤ ψI_num_MF) 0 / 2

lemma ψIBound_nonneg : 0 ≤ ψIBound := div_nonneg (DivDiscBound_nonneg _ _) zero_le_two

/-- `|ψI(z)| ≤ C e^{2π Im z}` for `Im z > 1/2` (Lemma 7.33). -/
theorem norm_ψI_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψI z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  have h := norm_div_Δ_le (by norm_num) ψI_num_MF (n₀ := 0) (by simp) hz
  rw [ψI_eq_half_mul_div_disc, norm_mul, ψIBound, mul_comm 2 π]
  norm_num at h ⊢
  linarith

/-- `|ψT(z)| ≤ C e^{2π Im z}` for `Im z > 1/2` (Lemma 7.33), with the constant of `ψI`, since
`ψT(z) = ψI(z + 1)`. -/
theorem norm_ψT_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψT z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  have h := norm_ψI_le (z := (1 : ℝ) +ᵥ z) (by rwa [vadd_im])
  rw [vadd_im] at h
  rwa [ψT, modular_slash_T_apply]

end MagicFunction.PsiBounds
