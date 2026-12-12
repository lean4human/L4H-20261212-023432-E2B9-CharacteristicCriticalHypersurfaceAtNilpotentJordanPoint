import Target

open Matrix Polynomial Set

private def Companion.field (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, 1; x 1, 0]

private theorem Companion.column_zero (i : Fin 2) :
    (fun x => Companion.field x i 0) = (fun x => x i) := by
  fin_cases i <;> rfl

private theorem Companion.column_one (i : Fin 2) :
    (fun x => Companion.field x i 1) = (fun _ => if i = 0 then 1 else 0) := by
  fin_cases i <;> rfl

private theorem Companion.coord_deriv (x : Fin 2 → ℝ) (i j : Fin 2) :
    fderiv ℝ (fun y : Fin 2 → ℝ => y i) x (Pi.single j 1) =
      if i = j then 1 else 0 := by
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
  simp [Pi.single_apply]

private theorem Companion.characteristic (i : Fin 2) (x : Fin 2 → ℝ) :
    -((Companion.field x).charpoly.coeff (2 - 1 - i.val)) = x i := by
  rw [Matrix.charpoly_fin_two]
  have tr : (Companion.field x).trace = x 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Companion.field]
  have det : (Companion.field x).det = -x 1 := by
    simp [Matrix.det_fin_two, Companion.field]
  rw [tr, det]
  fin_cases i <;> norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hs (k : ℕ) (i j : Fin 2) :
      ContDiffOn ℝ k (fun x => Companion.field x i j) univ := by
    fin_cases j
    · change ContDiffOn ℝ k (fun x => Companion.field x i 0) univ
      rw [Companion.column_zero]
      exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).contDiffOn
    · change ContDiffOn ℝ k (fun x => Companion.field x i 1) univ
      rw [Companion.column_one]
      exact contDiff_const.contDiffOn
  have ht (x : Fin 2 → ℝ) (i j k : Fin 2) :
      Finset.univ.sum (fun a : Fin 2 =>
        Companion.field x a j *
          fderivWithin ℝ (fun y => Companion.field y i k) univ x (Pi.single a 1) -
        Companion.field x a k *
          fderivWithin ℝ (fun y => Companion.field y i j) univ x (Pi.single a 1) -
        Companion.field x i a *
          fderivWithin ℝ (fun y => Companion.field y a k) univ x (Pi.single j 1) +
        Companion.field x i a *
          fderivWithin ℝ (fun y => Companion.field y a j) univ x (Pi.single k 1)) = 0 := by
    fin_cases j <;> fin_cases k <;> fin_cases i <;>
      simp [Fin.sum_univ_two, Companion.coord_deriv, Companion.field]
  have hc (x : Fin 2 → ℝ) : ∃ v : Fin 2 → ℝ,
      (Matrix.of (fun (i j : Fin 2) => Matrix.mulVec ((Companion.field x) ^ j.val) v i)).det ≠ 0 := by
    refine ⟨![0, 1], ?_⟩
    norm_num [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Companion.field]
  have hn : Companion.field (0 : Fin 2 → ℝ) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Companion.field]
  obtain ⟨V, _, hzero, _, hv, _⟩ :=
    claim 2 (by decide) univ 0 Companion.field isOpen_univ (mem_univ _) hs
      (fun x _ => ht x) (fun x _ => hc x) hn
  have hc₀ := (hv 0 hzero).mpr (by simp [Matrix.det_fin_two, Companion.field])
  have hfun (i : Fin 2) :
      (fun y : Fin 2 → ℝ => -((Companion.field y).charpoly.coeff (2 - 1 - i.val))) =
        fun y => y i := funext (Companion.characteristic i)
  dsimp only at hc₀
  simp only [hfun, fderivWithin_univ, Companion.coord_deriv] at hc₀
  norm_num [Matrix.det_fin_two] at hc₀
