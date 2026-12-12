import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (U : Set (Fin n → ℝ)) (p : Fin n → ℝ)
      (L : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U → p ∈ U →
      (∀ (k : ℕ) (i j : Fin n),
        ContDiffOn ℝ k (fun x => L x i j) U) →
      let coordinateDerivative := fun (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) =>
        fderivWithin ℝ f U x (Pi.single j 1)
      (∀ x ∈ U, ∀ i j k : Fin n,
        Finset.univ.sum (fun a : Fin n =>
          L x a j * coordinateDerivative (fun y => L y i k) a x -
          L x a k * coordinateDerivative (fun y => L y i j) a x -
          L x i a * coordinateDerivative (fun y => L y a k) j x +
          L x i a * coordinateDerivative (fun y => L y a j) k x) = 0) →
      (∀ x ∈ U, ∃ v : Fin n → ℝ,
        (Matrix.of (fun (i j : Fin n) => Matrix.mulVec ((L x) ^ j.val) v i)).det ≠ 0) →
      (L p) ^ n = 0 →
      let characteristic := fun (x : Fin n → ℝ) (i : Fin n) =>
        -((L x).charpoly.coeff (n - 1 - i.val))
      let critical := fun (x : Fin n → ℝ) =>
        (Matrix.of (fun (i j : Fin n) =>
          coordinateDerivative (fun y => characteristic y i) j x)).det = 0
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        (∀ x ∈ V, critical x ↔ (L x).det = 0) ∧
        ∃ h : (Fin n → ℝ) → ℝ,
          (∀ k : ℕ, ContDiffOn ℝ k h V) ∧
          (∀ x ∈ V, ((L x).det = 0 ↔ h x = 0) ∧
            (h x = 0 → fderivWithin ℝ h V x ≠ 0))
