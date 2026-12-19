import Mathlib
import Target

private def shiftEquiv (dx dy : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + dx, p.2 + dy)
  invFun p := (p.1 - dx, p.2 - dy)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma memℓp_comp_equiv (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (ρ : lp (fun _ : ℤ × ℤ => ℂ) 2) :
    Memℓp (fun p => ρ (e p)) 2 := by
  have h := lp.memℓp ρ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h ⊢
  exact (e.summable_iff (f := fun p => ‖ρ p‖ ^ (2 : ENNReal).toReal)).2 h

private noncomputable def shiftLp (dx dy : ℤ)
    (ρ : lp (fun _ : ℤ × ℤ => ℂ) 2) : lp (fun _ : ℤ × ℤ => ℂ) 2 :=
  ⟨fun p => ρ (shiftEquiv dx dy p), memℓp_comp_equiv (shiftEquiv dx dy) ρ⟩

private lemma norm_shiftLp (dx dy : ℤ) (ρ : lp (fun _ : ℤ × ℤ => ℂ) 2) :
    ‖shiftLp dx dy ρ‖ = ‖ρ‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  congr 1
  exact (shiftEquiv dx dy).tsum_eq (fun p => ‖ρ p‖ ^ (2 : ENNReal).toReal)

private lemma inner_shiftLp_y_conj (ρ : lp (fun _ : ℤ × ℤ => ℂ) 2) :
    inner ℂ ρ (shiftLp 0 (-1) ρ) = starRingEnd ℂ (inner ℂ ρ (shiftLp 0 1 ρ)) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.conj_tsum]
  rw [← (shiftEquiv 0 1).tsum_eq (fun p => inner ℂ (ρ p) (shiftLp 0 (-1) ρ p))]
  congr 1
  ext p
  simp only [RCLike.inner_apply, shiftLp, shiftEquiv, Equiv.coe_fn_mk,
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hp : (p.1 + 0 + 0, p.2 + 1 + -1) = p := by
    ext <;> simp
  rw [hp, mul_comm]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  obtain ⟨full, noJump, hnoJump, _, _, hspec⟩ := htarget 1 zero_lt_one
  have h4i_mem : (4 * Complex.I : ℂ) ∈ spectrum ℂ noJump := by
    rw [hspec]
    exact subset_convexHull ℝ _ (by simp)
  rw [spectrum.mem_iff] at h4i_mem
  let A : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2 :=
    algebraMap ℂ (lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2) (4 * Complex.I) -
      noJump
  let B : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2 :=
    (1 - Complex.I) • A
  let c : ℂ := (1 / 64 : ℂ)
  let M : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2 :=
    1 - c • B
  have hB_eq : ∀ ρ : lp (fun _ : ℤ × ℤ => ℂ) 2,
      B ρ = (8 : ℂ) • ρ - (2 : ℂ) • (shiftLp (-1) 0 ρ + shiftLp 1 0 ρ) +
        (2 * Complex.I) • (shiftLp 0 (-1) ρ + shiftLp 0 1 ρ) := by
    intro ρ
    ext ⟨x, y⟩
    have hT : noJump ρ (x, y) =
        Complex.I * ((ρ (x - 1, y) + ρ (x + 1, y)) - (ρ (x, y - 1) + ρ (x, y + 1))) +
          ((1 : ℝ) : ℂ) * ((ρ (x - 1, y) + ρ (x + 1, y)) +
            (ρ (x, y - 1) + ρ (x, y + 1)) - 4 * ρ (x, y)) := hnoJump ρ x y
    change (1 - Complex.I) * (4 * Complex.I * ρ (x, y) - noJump ρ (x, y)) =
      8 * ρ (x, y) - 2 * (ρ (x + -1, y + 0) + ρ (x + 1, y + 0)) +
        2 * Complex.I * (ρ (x + 0, y + -1) + ρ (x + 0, y + 1))
    rw [hT]
    have hsub1 : x + -1 = x - 1 := by ring
    have hsub2 : y + -1 = y - 1 := by ring
    simp only [hsub1, hsub2, add_zero, Complex.ofReal_one, one_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hB_norm : ∀ ρ : lp (fun _ : ℤ × ℤ => ℂ) 2, ‖B ρ‖ ≤ 16 * ‖ρ‖ := by
    intro ρ
    rw [hB_eq ρ]
    have h1 : ‖(8 : ℂ) • ρ‖ = 8 * ‖ρ‖ := by
      rw [norm_smul]; norm_num
    have h2 : ‖(2 : ℂ) • (shiftLp (-1) 0 ρ + shiftLp 1 0 ρ)‖ ≤ 4 * ‖ρ‖ := by
      rw [norm_smul]
      have htri : ‖shiftLp (-1) 0 ρ + shiftLp 1 0 ρ‖ ≤ 2 * ‖ρ‖ := by
        calc ‖shiftLp (-1) 0 ρ + shiftLp 1 0 ρ‖
            ≤ ‖shiftLp (-1) 0 ρ‖ + ‖shiftLp 1 0 ρ‖ := norm_add_le _ _
          _ = ‖ρ‖ + ‖ρ‖ := by rw [norm_shiftLp, norm_shiftLp]
          _ = 2 * ‖ρ‖ := by ring
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2norm]
      linarith
    have h3 : ‖(2 * Complex.I) • (shiftLp 0 (-1) ρ + shiftLp 0 1 ρ)‖ ≤ 4 * ‖ρ‖ := by
      rw [norm_smul]
      have htri : ‖shiftLp 0 (-1) ρ + shiftLp 0 1 ρ‖ ≤ 2 * ‖ρ‖ := by
        calc ‖shiftLp 0 (-1) ρ + shiftLp 0 1 ρ‖
            ≤ ‖shiftLp 0 (-1) ρ‖ + ‖shiftLp 0 1 ρ‖ := norm_add_le _ _
          _ = ‖ρ‖ + ‖ρ‖ := by rw [norm_shiftLp, norm_shiftLp]
          _ = 2 * ‖ρ‖ := by ring
      have h2i : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
      rw [h2i]
      linarith
    calc ‖(8 : ℂ) • ρ - (2 : ℂ) • (shiftLp (-1) 0 ρ + shiftLp 1 0 ρ) +
            (2 * Complex.I) • (shiftLp 0 (-1) ρ + shiftLp 0 1 ρ)‖
        ≤ ‖(8 : ℂ) • ρ - (2 : ℂ) • (shiftLp (-1) 0 ρ + shiftLp 1 0 ρ)‖ +
            ‖(2 * Complex.I) • (shiftLp 0 (-1) ρ + shiftLp 0 1 ρ)‖ := norm_add_le _ _
      _ ≤ (‖(8 : ℂ) • ρ‖ + ‖(2 : ℂ) • (shiftLp (-1) 0 ρ + shiftLp 1 0 ρ)‖) +
            ‖(2 * Complex.I) • (shiftLp 0 (-1) ρ + shiftLp 0 1 ρ)‖ := by
              gcongr; exact norm_sub_le _ _
      _ ≤ 8 * ‖ρ‖ + 4 * ‖ρ‖ + 4 * ‖ρ‖ := by linarith
      _ = 16 * ‖ρ‖ := by ring
  have hB_re : ∀ ρ : lp (fun _ : ℤ × ℤ => ℂ) 2,
      4 * ‖ρ‖ ^ 2 ≤ RCLike.re (inner ℂ ρ (B ρ)) := by
    intro ρ
    rw [hB_eq ρ, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_add_right, inner_add_right]
    have hself : inner ℂ ρ ρ = ((‖ρ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K ρ
    have hx1 : RCLike.re (inner ℂ ρ (shiftLp (-1) 0 ρ)) ≤ ‖ρ‖ ^ 2 := by
      calc RCLike.re (inner ℂ ρ (shiftLp (-1) 0 ρ))
          ≤ ‖inner ℂ ρ (shiftLp (-1) 0 ρ)‖ := RCLike.re_le_norm _
        _ ≤ ‖ρ‖ * ‖shiftLp (-1) 0 ρ‖ := norm_inner_le_norm _ _
        _ = ‖ρ‖ ^ 2 := by rw [norm_shiftLp]; ring
    have hx2 : RCLike.re (inner ℂ ρ (shiftLp 1 0 ρ)) ≤ ‖ρ‖ ^ 2 := by
      calc RCLike.re (inner ℂ ρ (shiftLp 1 0 ρ))
          ≤ ‖inner ℂ ρ (shiftLp 1 0 ρ)‖ := RCLike.re_le_norm _
        _ ≤ ‖ρ‖ * ‖shiftLp 1 0 ρ‖ := norm_inner_le_norm _ _
        _ = ‖ρ‖ ^ 2 := by rw [norm_shiftLp]; ring
    have hy : RCLike.re ((2 * Complex.I) *
        (inner ℂ ρ (shiftLp 0 (-1) ρ) + inner ℂ ρ (shiftLp 0 1 ρ))) = 0 := by
      rw [inner_shiftLp_y_conj ρ]
      generalize inner ℂ ρ (shiftLp 0 1 ρ) = z
      change ((2 * Complex.I) * (starRingEnd ℂ z + z)).re = 0
      simp
    simp only [map_add, map_sub, hy, add_zero]
    have h8 : RCLike.re ((8 : ℂ) * inner ℂ ρ ρ) = 8 * ‖ρ‖ ^ 2 := by
      have hcast : (8 : ℂ) * ((‖ρ‖ : ℂ) ^ 2) = ((8 * ‖ρ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hself, hcast]
      exact Complex.ofReal_re _
    have h2 : RCLike.re ((2 : ℂ) * (inner ℂ ρ (shiftLp (-1) 0 ρ) + inner ℂ ρ (shiftLp 1 0 ρ))) =
        2 * (RCLike.re (inner ℂ ρ (shiftLp (-1) 0 ρ)) + RCLike.re (inner ℂ ρ (shiftLp 1 0 ρ))) := by
      simp
    rw [h8, h2]
    linarith
  have hM_bound : ∀ ρ : lp (fun _ : ℤ × ℤ => ℂ) 2, ‖M ρ‖ ≤ Real.sqrt (15 / 16) * ‖ρ‖ := by
    intro ρ
    have hM_apply : M ρ = ρ - c • B ρ := rfl
    rw [hM_apply]
    have hsq : ‖ρ - c • B ρ‖ ^ 2 ≤ (15 / 16 : ℝ) * ‖ρ‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      have hc_re : RCLike.re (inner ℂ ρ (c • B ρ)) = (1 / 64 : ℝ) * RCLike.re (inner ℂ ρ (B ρ)) := by
        rw [inner_smul_right]
        change ((1 / 64 : ℂ) * inner ℂ ρ (B ρ)).re = (1 / 64 : ℝ) * (inner ℂ ρ (B ρ)).re
        simp [Complex.mul_re]
      have hc_norm : ‖c • B ρ‖ ≤ (1 / 4 : ℝ) * ‖ρ‖ := by
        rw [norm_smul]
        have hc_n : ‖c‖ = (1 / 64 : ℝ) := by
          change ‖(1 / 64 : ℂ)‖ = (1 / 64 : ℝ)
          norm_num
        rw [hc_n]
        have hb := hB_norm ρ
        linarith
      have hc_norm_sq : ‖c • B ρ‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖ρ‖ ^ 2 := by
        have h1 : ‖c • B ρ‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖ρ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc_norm 2
        linarith
      have hre := hB_re ρ
      rw [hc_re]
      linarith
    have hnonneg : 0 ≤ Real.sqrt (15 / 16) * ‖ρ‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 16), norm_nonneg (ρ - c • B ρ)]
  have hM_norm_le : ‖M‖ ≤ Real.sqrt (15 / 16) :=
    ContinuousLinearMap.opNorm_le_bound M (Real.sqrt_nonneg _) hM_bound
  have hM_norm_lt : ‖M‖ < 1 := by
    refine lt_of_le_of_lt hM_norm_le ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hunit_cB : IsUnit (c • B) := by
    have h1 : 1 - M = c • B := by
      change 1 - (1 - c • B) = c • B
      abel
    rw [← h1]
    exact isUnit_one_sub_of_norm_lt_one hM_norm_lt
  have hunit_A : IsUnit A := by
    have hcb : c • B = (c * (1 - Complex.I)) • A := by
      change c • ((1 - Complex.I) • A) = (c * (1 - Complex.I)) • A
      rw [smul_smul]
    rw [hcb] at hunit_cB
    have hscalar : c * (1 - Complex.I) ≠ 0 := by
      change (1 / 64 : ℂ) * (1 - Complex.I) ≠ 0
      intro h0
      have h1 : (1 - Complex.I : ℂ) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · norm_num at h
        · exact h
      have h2 : (1 - Complex.I).re = 0 := by rw [h1]; simp
      simp at h2
    have hunit_s : IsUnit (algebraMap ℂ
        (lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2)
        (c * (1 - Complex.I))) :=
      (Ne.isUnit hscalar).map _
    have hprod : (algebraMap ℂ
        (lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2)
        (c * (1 - Complex.I))) * A = (c * (1 - Complex.I)) • A :=
      (Algebra.smul_def _ _).symm
    rw [← hprod] at hunit_cB
    rcases hunit_s with ⟨u, hu⟩
    have hmul : IsUnit ((u⁻¹ : (lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2)ˣ) *
        ((u : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2) * A)) := by
      rw [hu]
      exact (u⁻¹).isUnit.mul hunit_cB
    simpa [mul_assoc] using hmul
  exact h4i_mem hunit_A
