import Mathlib

open Matrix

-- Thermal model, note.tex Eq. (eq:thermal):
--   T(ρ) = Tr_A[U(ρ ⊗ P_0/g)U†], [U, H_S ⊗ I + I ⊗ H_A] = 0,
-- with H_A on a nonzero finite-dimensional space, P_0 its full ground-space
-- projector, g = Tr P_0. The ancilla Hamiltonian is written in an eigenbasis,
-- H_A = diag(e) (WLOG: conjugating the ancilla by a unitary leaves T unchanged).

/-- `a` lies in the ground eigenspace of `H_A = diag(e)` (minimal energy). -/
def ngGround {m : ℕ} (e : Fin m → ℝ) (a : Fin m) : Prop := ∀ b, e a ≤ e b

/-- Ground degeneracy `g = Tr P_0`. -/
noncomputable def ngGroundDeg {m : ℕ} (e : Fin m → ℝ) : ℕ := by
  classical exact (Finset.univ.filter (fun a => ngGround e a)).card

/-- Full ground-space projector `P_0` of `H_A = diag(e)`. -/
noncomputable def ngGroundProj {m : ℕ} (e : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ := by
  classical exact Matrix.diagonal (fun a => if ngGround e a then 1 else 0)

/-- Total Hamiltonian `H_S ⊗ I + I ⊗ H_A` with `H_S = diag(E)`, `H_A = diag(e)`. -/
noncomputable def ngTotalH {n m : ℕ} (E : Fin n → ℝ) (e : Fin m → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.kroneckerMap (· * ·) (Matrix.diagonal (fun j => (E j : ℂ)))
      (1 : Matrix (Fin m) (Fin m) ℂ) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.diagonal (fun a => (e a : ℂ)))

/-- `Tr_A[U (ρ ⊗ ω) U†]` (partial trace over the ancilla). -/
noncomputable def ngOut {n m : ℕ} (U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (ω : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => ∑ a, (U * Matrix.kroneckerMap (· * ·) ρ ω * star U) (j, a) (k, a)

/-- The ground-space thermal output `Tr_A[U(ρ ⊗ P_0/g)U†]`. -/
noncomputable def ngThermalOut {n m : ℕ} (U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    (e : Fin m → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ngOut U ρ (((ngGroundDeg e : ℂ))⁻¹ • ngGroundProj e)

/-- `U` is an energy-conserving unitary on system ⊗ ancilla: unitary and
`[U, H_S ⊗ I + I ⊗ H_A] = 0`. -/
def ngEnergyConserving {n m : ℕ} (E : Fin n → ℝ) (e : Fin m → ℝ)
    (U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n × Fin m) ℂ ∧ U * ngTotalH E e = ngTotalH E e * U

/-- `‖A‖_1 > c`, using the variational formula `‖A‖_1 = max_{W unitary} |Tr(W A)|`
for the trace norm (sum of singular values). -/
def ngTraceNormGt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : Prop :=
  ∃ W : Matrix (Fin n) (Fin n) ℂ, W ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ c < ‖Matrix.trace (W * A)‖

/-- `B` of note.tex Eq. (eq:data). -/
noncomputable def ngB : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 3/5, 4/5; 3/5, 4/5 * Complex.I]

/-- `C = B B†` of Eq. (eq:data). -/
noncomputable def ngC : Matrix (Fin 4) (Fin 4) ℂ := ngB * ngBᴴ

/-- `ρ = |+⟩⟨+|`, `|+⟩ = (1/2) ∑_j |j⟩`. -/
noncomputable def ngRho : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun _ _ => (1 / 4 : ℂ)

/-- Corollary (cor:robust): with `H_S = diag(0,1,3,7)`, every ground-space thermal output
`τ = T(ρ)` satisfies `‖τ - σ‖_1 > 10⁻⁸`, where `σ = C/4`. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 0 < m →
  ∀ (e : Fin m → ℝ) (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ),
    ngEnergyConserving ![0, 1, 3, 7] e U →
    ngTraceNormGt (ngThermalOut U e ngRho - (1 / 4 : ℂ) • ngC) (1 / 10 ^ 8)
