import ClassicalFPP.SplitSymplecticEndRealLinePerp

/-! The complementary quotient of the real symplectic line parabolic. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)
local notation "V" => (Fin n ⊕ Fin n) → ℝ
local notation "e₀" => (Pi.single (Sum.inl i) (1 : ℝ) : V)

/-- The active isotropic line lies in its symplectic perpendicular. -/
theorem realLine_mem_perp : e₀ ∈ realLinePerp n i := by
  change realLinePerpFunctional n i e₀ = 0
  simp [realLinePerpFunctional]

/-- The restricted linear action on the symplectic perpendicular. -/
def realLinePerpAction (p : realLineParabolic n i) :
    Module.End ℝ (realLinePerp n i) :=
  (Matrix.toLin' p.val.val).restrict (fun v hv => realLinePerp_stable n i p v hv)

/-- The distinguished line, regarded as a subspace of its perpendicular. -/
def realLineInsidePerp : Submodule ℝ (realLinePerp n i) :=
  ℝ ∙ (⟨e₀, realLine_mem_perp n i⟩ : realLinePerp n i)

theorem realLinePerpAction_line (p : realLineParabolic n i) :
    realLinePerpAction n i p ⟨e₀, realLine_mem_perp n i⟩ =
      realLineScalar n i p • (⟨e₀, realLine_mem_perp n i⟩ : realLinePerp n i) := by
  apply Subtype.ext
  exact realLineScalar_action n i p

theorem realLineInsidePerp_stable (p : realLineParabolic n i) :
    realLineInsidePerp n i ≤ (realLineInsidePerp n i).comap (realLinePerpAction n i p) := by
  apply Submodule.span_le.mpr
  intro v hv
  have hv' : v = (⟨e₀, realLine_mem_perp n i⟩ : realLinePerp n i) :=
    Set.mem_singleton_iff.mp hv
  subst v
  change realLinePerpAction n i p ⟨e₀, realLine_mem_perp n i⟩ ∈ realLineInsidePerp n i
  rw [realLinePerpAction_line]
  exact (realLineInsidePerp n i).smul_mem _ (Submodule.mem_span_singleton_self _)

/-- The induced linear action on the complementary symplectic quotient. -/
def realLeviQuotientAction (p : realLineParabolic n i) :
    Module.End ℝ ((realLinePerp n i) ⧸ realLineInsidePerp n i) :=
  (realLineInsidePerp n i).mapQ (realLineInsidePerp n i)
    (realLinePerpAction n i p) (realLineInsidePerp_stable n i p)

theorem realLeviQuotientAction_mul (p q : realLineParabolic n i) :
    realLeviQuotientAction n i (p * q) =
      (realLeviQuotientAction n i p).comp (realLeviQuotientAction n i q) := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro v
  change (⟦realLinePerpAction n i (p * q) v⟧ :
      (realLinePerp n i) ⧸ realLineInsidePerp n i) =
    ⟦realLinePerpAction n i p (realLinePerpAction n i q v)⟧
  congr 1
  apply Subtype.ext
  change (p.val.val * q.val.val) *ᵥ v.val =
    p.val.val *ᵥ (q.val.val *ᵥ v.val)
  exact (Matrix.mulVec_mulVec v.val p.val.val q.val.val).symm

theorem realLeviQuotientAction_one :
    realLeviQuotientAction n i 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro v
  change (⟦realLinePerpAction n i 1 v⟧ :
      (realLinePerp n i) ⧸ realLineInsidePerp n i) = ⟦v⟧
  congr 1
  apply Subtype.ext
  simp [realLinePerpAction]

/-- The real-line parabolic representation on the complementary quotient. -/
def realLeviQuotientRepresentation :
    realLineParabolic n i →* Module.End ℝ
      ((realLinePerp n i) ⧸ realLineInsidePerp n i) where
  toFun := realLeviQuotientAction n i
  map_one' := realLeviQuotientAction_one n i
  map_mul' p q := by
    simpa only [Module.End.mul_eq_comp] using realLeviQuotientAction_mul n i p q

end ClassicalFPP.SplitSymplecticEnd
