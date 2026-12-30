import ClassicalFPP.SectionNineTwistedIndex
import ClassicalFPP.SectionNineIndex
import ClassicalFPP.SectionNineReciprocity
import ClassicalFPP.SectionNineSeparation

/-! Negative multiplicity for the specified spherical quotient of a real,
complex or quaternionic general linear group. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {γ : PairConjugation P} {Z : HC.{0} R.pair} {U τ : CompactType A}

theorem SphericalComparison.index {F : Factor}
    (M : SphericalComparison R γ Z U τ F.ν F.kind.dimension)
    (i : Fin F.n) (hi : F.kind.dimension < F.ν i.castSucc - F.ν i.succ) :
    NegativeIndexAtLeast M.form.toForm Z.obj.compactAction (R.action τ.action) 1 := by
  let n := F.n
  have hd := F.kind.dimension_pos
  obtain ⟨x,hx⟩ := M.operators.negative hd F.symmetry F.order i hi (traceForm n)
    (traceForm_continuous n) traceForm_pos (fun _ h h' ↦ M.operators.reversal_adjoint hd h h')
  let q : M.principal.obj.compactAction.IntertwiningMap Z.obj.compactAction :=
    ⟨GK.linear M.quotient.hom,fun k ↦ LinearMap.ext (GK.group M.quotient.hom k)⟩
  apply (negative_index_one M.form.toForm).mpr
  refine ⟨q.comp (M.reciprocity x),?_⟩
  exact (M.image x).trans_lt (mul_neg_of_pos_of_neg M.scale_pos hx)

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- An irreducible summand of the tensor product with the specified
traceless compact representation. -/
def TensorNeighbor (σ : RationalRepresentation A W) (μ θ : CompactType A) : Prop :=
  letI := σ
  letI := μ.action
  θ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) W)

/-- The index comparison for the restored twist, in the normalization
positive on the prescribed lowest type. The index is taken on compact
multiplicity spaces, so it is independent of their underlying type dimensions.
For a complex factor the cited spherical theorem concerns the adjoint
type directly and does not require a factorization of its trace form. -/
inductive IndexComparison (R : P.Presentation) (Z : HC.{0} R.pair)
    (H : (inCoordinates R Z).InvariantHermitianForm γ) (θ : CompactType A) (F : Factor) :
    Prop where
  | mk {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
      {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {γ' : PairConjugation P'}
      (R' : P'.Presentation) (Y : HC.{0} R'.pair) (U' τ' : CompactType A')
      (M : SphericalComparison R' γ' Y U' τ' F.ν F.kind.dimension)
      (comparison : ∀ r,
        NegativeIndexAtLeast M.form.toForm Y.obj.compactAction (R'.action τ'.action) r →
        NegativeIndexAtLeast H.toForm Z.obj.compactAction (R.action θ.action) r)
  | adjoint {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
      {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {γ' : PairConjugation P'}
      {a : ℝ} (kind : F.kind = .complex a)
      (R' : P'.Presentation) (Y : HC.{0} R'.pair) (τ' : CompactType A')
      (G : (inCoordinates (P := P') R' Y).InvariantHermitianForm γ')
      (simple : Simple Y) (nondegenerate : G.toForm.Nondegenerate)
      (positive : ∃ v : Y.obj.V, (∀ k, Y.obj.compactAction k v = v) ∧ 0 < (G.toForm v v).re)
      (spherical : ∀ i : Fin F.n, 2 < F.ν i.castSucc - F.ν i.succ →
        NegativeIndexAtLeast G.toForm Y.obj.compactAction (R'.action τ'.action) 1)
      (comparison : ∀ r,
        NegativeIndexAtLeast G.toForm Y.obj.compactAction (R'.action τ'.action) r →
        NegativeIndexAtLeast H.toForm Z.obj.compactAction (R.action θ.action) r)

/-- Restoration of the distinguished twist in Proposition 9.2. The
comparison on the restored factor is the negative-index inequality of
Vogan, Proposition 10.2(b). The effect of the twist itself follows from
the identification of the two compact multiplicity spaces. -/
theorem IndexComparison.of_restored {H : (inCoordinates R Z).InvariantHermitianForm γ}
    {θ : CompactType A} {F : Factor}
    {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
    {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {γ' : PairConjugation P'}
    {R' : P'.Presentation} {Y : HC.{0} R'.pair} {U' τ' : CompactType A'}
    (M : SphericalComparison R' γ' Y U' τ' F.ν F.kind.dimension)
    {Y' : HC.{0} R'.pair} (B : (inCoordinates R' Y').InvariantHermitianForm γ')
    {χ : R'.K → ℂ} (e : Twisted χ Y'.obj.compactAction Y.obj.compactAction)
    (σ : Representation ℂ R'.K (Fin τ'.dim → ℂ))
    (hσ : ∀ k x, σ k x = χ k • R'.action τ'.action k x)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ w : Y.obj.V,
      (B.toForm (e.e.symm w) (e.e.symm w)).re = c * (M.form.toForm w w).re)
    (transfer : ∀ r, NegativeIndexAtLeast B.toForm Y'.obj.compactAction σ r →
      NegativeIndexAtLeast H.toForm Z.obj.compactAction (R.action θ.action) r) :
    IndexComparison R Z H θ F :=
  .mk R' Y U' τ' M fun r h ↦ transfer r (e.negativeIndex hσ hc he h)

theorem IndexComparison.negative {H : (inCoordinates R Z).InvariantHermitianForm γ}
    {θ : CompactType A} {F : Factor} (c : IndexComparison R Z H θ F)
    (i : Fin F.n) (hi : F.kind.dimension < F.ν i.castSucc - F.ν i.succ) :
    ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  rw [← inCoordinates_isotypic R Z θ]
  apply negative_vector_of_index H.toForm
  cases c with
  | mk L Y U' τ' M h => exact h 1 (M.index (F := F) i hi)
  | adjoint hk L Y τ' G _ _ _ h hcomp =>
    rw [hk] at hi
    exact hcomp 1 (h i hi)

/-- Transfer in Proposition 9.2 with the compact tensor occurrences and
the negative-index comparisons for the individual factors specified. -/
theorem factor_transfer {κ : Type*} {m : ℕ} {Λ a : Fin (m+1) → ℝ}
    (D : SpectralData Λ a κ) (hΛ : Antitone Λ) (i : Fin m) (hi : 1 < Λ i.castSucc - Λ i.succ)
    (hno : ∀ z, ¬D.Outer z)
    (H : (inCoordinates R Z).InvariantHermitianForm γ)
    (σ : RationalRepresentation A W) (μ : CompactType A)
    (transfer : ∀ k, 0 < (D.factor k).n →
      ∃ θ, TensorNeighbor σ μ θ ∧ IndexComparison R Z H θ (D.factor k)) :
    ∃ θ, TensorNeighbor σ μ θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨k,j,hj⟩ := D.violating hΛ i hi hno
  obtain ⟨θ,hθ,hc⟩ := transfer k (Nat.zero_lt_of_lt j.isLt)
  exact ⟨θ,hθ,hc.negative j hj⟩

end ClassicalFPP.SectionNine
