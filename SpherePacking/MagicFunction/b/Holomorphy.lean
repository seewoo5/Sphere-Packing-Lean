/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import SpherePacking.MagicFunction.b.Defs

import SpherePacking.MagicFunction.AnalyticContinuation
import SpherePacking.MagicFunction.b.Basic
import SpherePacking.MagicFunction.b.PsiBounds

/-!
# Holomorphy of the integrals `Jⱼ`

We show that the contour integrals `Jⱼ` defining `b` are holomorphic in `s`, by differentiation
under the integral sign using the bounds of `lemma:psi-bound`. This gives `analyticOnNhd_b'Complex`.

## Main results

* `differentiable_J₁'Complex`, …, `differentiable_J₅'Complex`: `Jⱼ'Complex` is entire.
* `differentiableOn_J₆'Complex`: `J₆'Complex` is holomorphic on `Re s > -1`.
-/

@[expose] public section

open Set MeasureTheory Real Complex MagicFunction.DoubleZeroes MagicFunction.Parametrisations

namespace MagicFunction

open b.ComplexIntegrands b.RealIntegrands b.ComplexIntegrals PsiBounds

private theorem norm_ψS'_neg_inv_I_mul_mul_sq_le {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ‖ψS' (-1 / (I * t)) * (I * t) ^ 2‖ ≤ ψSBound := by
  have hinv : -1 / (I * t) = I * ((t⁻¹ : ℝ) : ℂ) := by
    simp [ofReal_inv, div_eq_mul_inv, Complex.inv_I, mul_comm]
  have hψ := norm_ψS'_le (z := I * ((t⁻¹ : ℝ) : ℂ))
    (by simpa using one_half_lt_one.trans_le ((one_le_inv₀ ht.1).2 ht.2))
  have h₁ : ‖ψS' (I * ((t⁻¹ : ℝ) : ℂ))‖ ≤ ψSBound := by
    refine hψ.trans (mul_le_of_le_one_right ψSBound_nonneg (Real.exp_le_one_iff.2 ?_))
    simpa using mul_nonneg pi_pos.le (inv_nonneg.2 ht.1.le)
  rw [hinv, norm_mul, norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_mul h₁ (pow_le_one₀ ht.1.le ht.2) (by positivity) ψSBound_nonneg).trans_eq
    (mul_one _)

private theorem intervalIntegrable_of_continuousOn_Ioc {f : ℝ → ℂ} {C : ℝ}
    (hf : ContinuousOn f (Ioc 0 1)) (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (C := C) measure_Ioc_lt_top.ne).mono'
    (hf.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hC))

@[fun_prop]
theorem differentiable_J₁'Complex : Differentiable ℂ J₁'Complex := by
  have h : J₁'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, I * ψT' (z₁' t) * cexp (π * I * s * z₁' t) := by
    ext s
    simp [J₁'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₁'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψT'.comp
    continuous_z₁'.continuousOn z₁'_mapsto) fun t ht ↦ ?_
  rw [ψS_slash_ST_explicit₁ ht,
    show z₁' t + 1 = I * t by rw [z₁'_eq_of_mem (Ioc_subset_Icc_self ht)]; ring]
  exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht

@[fun_prop]
theorem differentiable_J₂'Complex : Differentiable ℂ J₂'Complex := by
  have h : J₂'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, ψT' (z₂' t) * cexp (π * I * s * z₂' t) := by
    ext s
    simp [J₂'Complex]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp (ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one (continuousOn_ψT'.comp continuous_z₂'.continuousOn z₂'_mapsto))
    continuous_z₂'.continuousOn

@[fun_prop]
theorem differentiable_J₃'Complex : Differentiable ℂ J₃'Complex := by
  have {t} (ht : t ∈ Ioc 0 1): z₃' t - 1 = I * t := by
    rw [z₃'_eq_of_mem (mem_Icc_of_Ioc ht)]
    ring
  have h : J₃'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, I * ψT' (z₃' t) * cexp (π * I * s * z₃' t) := by
    ext s
    simp [J₃'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₃'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψT'.comp
      continuous_z₃'.continuousOn z₃'_mapsto) fun t ht ↦ ?_
  rw [ψS_slash_TSTS_explicit (im_z₃'_pos ht), this ht]
  exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht

@[fun_prop]
theorem differentiable_J₄'Complex : Differentiable ℂ J₄'Complex := by
  have h : J₄'Complex = fun s ↦
      ∫ t in (0 : ℝ)..1, -1 * ψT' (z₄' t) * cexp (π * I * s * z₄' t) := by
    ext s
    simp [J₄'Complex, mul_assoc]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp ((ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one (continuousOn_ψT'.comp continuous_z₄'.continuousOn z₄'_mapsto)).const_mul (-1))
    continuous_z₄'.continuousOn

@[fun_prop]
theorem differentiable_J₅'Complex : Differentiable ℂ J₅'Complex := by
  have hint : IntervalIntegrable (fun t ↦ ψI' (z₅' t)) volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψI'.comp
      continuous_z₅'.continuousOn z₅'_mapsto) fun t ht ↦ ?_
    rw [ψS_slash_S_explicit₅ ht, z₅'_eq_of_mem (Ioc_subset_Icc_self ht)]
    exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht
  have h : J₅'Complex = fun s ↦
      -2 * ∫ t in (0 : ℝ)..1, I * ψI' (z₅' t) * cexp (π * I * s * z₅' t) := by
    ext s
    simp [J₅'Complex, mul_assoc]
  rw [h]
  exact (differentiable_intervalIntegral_mul_cexp (hint.const_mul I)
    continuous_z₅'.continuousOn).const_mul _

private theorem norm_Ψ₆_le (s : ℂ) {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) :
    ‖Ψ₆ s t‖ ≤ ψSBound * rexp (-(π * (s.re + 1)) * t) := by
  have hz : z₆' t = I * t := z₆'_eq_of_mem ht
  have hψ := norm_ψS'_le (z := I * t) (by simpa using one_half_lt_one.trans_le ht)
  have harg : π * I * s * (I * t) = -(π * t : ℝ) * s := by
    push_cast
    linear_combination (π * t * s) * I_sq
  rw [Ψ₆_apply, Ψ₆'_apply, hz, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_exp, harg,
    neg_mul, neg_re, re_ofReal_mul]
  calc
    _ ≤ ψSBound * rexp (-π * t) * rexp (-(π * t * s.re)) := by
      gcongr
      simpa using hψ
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

@[fun_prop]
theorem differentiableOn_J₆'Complex : DifferentiableOn ℂ J₆'Complex {s | -1 < s.re} := by
  intro s₀ (hs₀ : -1 < s₀.re)
  obtain ⟨σ, hσ, hσs₀⟩ := exists_between hs₀
  set c := π * (σ + 1) with hc_def
  have hc : 0 < c := mul_pos pi_pos (by linarith)
  have hcont (s : ℂ) : ContinuousOn (Ψ₆ s) (Ici 1) :=
    continuousOn_const.mul ((continuousOn_ψS'.comp continuous_z₆'.continuousOn z₆'_mapsto).mul
      (continuousOn_const.mul continuous_z₆'.continuousOn).cexp)
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s (t : ℝ) ↦ Ψ₆ s t * (π * I * z₆' t))
    (bound := fun t : ℝ ↦ ψSBound * π * ‖(t : ℂ) * cexp (-(c : ℂ) * t)‖)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hσs₀) ?_ ?_ ?_ ?_ ?_ ?_)
    |>.2.const_mul (-2)).differentiableAt
  · exact .of_forall fun s ↦ (hcont s).aestronglyMeasurable measurableSet_Ici
  · refine Integrable.mono' (((integrableOn_exp_mul_Ioi
      (neg_lt_zero.2 (mul_pos pi_pos (by linarith : 0 < s₀.re + 1))) 0).mono_set
      (Ici_subset_Ioi.2 one_pos)).const_mul ψSBound)
      ((hcont s₀).aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun t ht ↦ norm_Ψ₆_le s₀ ht))
  · exact ((hcont s₀).mul (continuousOn_const.mul continuous_z₆'.continuousOn))
      |>.aestronglyMeasurable measurableSet_Ici
  · refine (ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun t ht s (hs : σ < s.re) ↦ ?_)
    have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht
    have hl : ‖(π : ℂ) * I * z₆' t‖ = π * t := by
      rw [z₆'_eq_of_mem ht, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real,
        Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg ht0]
      ring
    have hr : ‖(t : ℂ) * cexp (-(c : ℂ) * t)‖ = t * rexp (-c * t) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht0, Complex.norm_exp]
      congr 2
      simp
    rw [norm_mul, hl, hr, hc_def]
    calc
      _ ≤ ψSBound * rexp (-(π * (s.re + 1)) * t) * (π * t) := by
        gcongr
        exact norm_Ψ₆_le s ht
      _ ≤ ψSBound * rexp (-(π * (σ + 1)) * t) * (π * t) := by gcongr; exact ψSBound_nonneg
      _ = _ := by ring
  · exact (IntegrableOn.mono_set (integrableOn_ofReal_mul_cexp_neg_mul (w := (c : ℂ))
      (by simpa using hc)).norm (Ici_subset_Ioi.2 one_pos)).const_mul _
  · refine .of_forall fun t s _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℂ ↦ π * I * s * z₆' t) (π * I * z₆' t) s :=
      (hasDerivAt_const_mul (π * I : ℂ)).mul_const (z₆' t)
    exact ((hlin.cexp.const_mul (ψS' (z₆' t))).const_mul I).congr_deriv
      (by simp; ring)

end MagicFunction
