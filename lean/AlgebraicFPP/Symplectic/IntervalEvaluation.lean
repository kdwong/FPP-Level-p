import AlgebraicFPP.Symplectic.IntervalRepresentation

/-! The angular condition and first variation on the inducing fibre. -/

noncomputable section
open CategoryTheory WithConv Matrix
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum

variable {R g W : Type} [CommRing R] [HopfAlgebra ℂ R]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates R g} [P.Presentation]
    [AddCommGroup W] [Module ℂ W] {X : Representations.{0} P}
    {p q : ℕ}
local notation "V[" n "]" => Fin n → ℂ

variable {d : UnitaryBlockDatum p q} {a b : Fin d.length} {r : Bool}
    {S : Finset (d.Pairs a)} {i : d.Pairs a} {Q : LocalForm} {D : CompactVariation X W}
    (J : d.IntervalRepresentation a b r S i Q D)

namespace IntervalRepresentation

theorem angular_evaluation (φ : Module.Dual ℂ W) (v : Fin J.m)
    (k : Fin d.length) (ak : a ≤ k) (kb : k ≤ b) (j : d.Pairs k) :
    let x := J.lowest (Pi.basisFun ℂ (Fin J.m) v)
    ((d.entry r a + J.weight v k j : ℝ) : ℂ) * φ (D.value x) =
      ((2 * (d.block k).content : ℝ) : ℂ) * φ (D.value x) := by
  obtain ⟨H,h₁,h₂⟩ := J.angular k ak kb j
  have h := h₂ (J.lowest (Pi.basisFun ℂ (Fin J.m) v))
  rw [h₁,map_smul] at h
  have he := congrArg φ h
  rw [map_smul,map_smul] at he
  exact he

abbrev initialVariation : (V[J.l]) →ₗ[ℂ] X.V :=
  (CompactVariation.tensorAction (S := X) J.lowest D.derivative).comp J.source

theorem variation_evaluation (φ : Module.Dual ℂ W)
    (Y : Matrix (d.Pairs a) (d.Pairs a) ℂ) (v : V[J.m]) :
    φ (D.value (J.initialVariation (J.tensor Y v))) =
      (∑ j ∈ S, Y j j) * φ (D.value (J.lowest v)) := by
  unfold initialVariation
  rw [LinearMap.comp_apply,J.pure,CompactVariation.tensorAction_apply,
    D.eval_derivative,J.split,map_smul,smul_eq_mul]

include J in
/-- All identities of the compact tensor test follow from the two
ordinary actions, their normalized intertwiner and the stated compact
data. The evaluation is chosen after the compact map, and may vanish
on a proper subspace of the lowest type. -/
theorem picture : Nonempty (d.IntervalPicture a b r S i Q) := by
  obtain ⟨φ,hφ⟩ := D.exists_coefficient J.lowest J.nonzero J.stable
  obtain ⟨pos,neg,δ,hd,hT,hp,hn⟩ := D.projected_actions J.lowest J.target
    J.source J.project J.injective J.occurrence J.A J.normalized
  obtain ⟨N,left,right,atOne,eq,ev⟩ :=
    finite_compact_span J.target J.initialVariation (φ.comp D.value)
  exact ⟨{
    toCompactRay := J.toCompactRay
    m := J.m
    weight := J.weight
    value := (φ.comp D.value).comp J.lowest
    nonzero := hφ
    equivariant := J.angular_evaluation φ
    D := J.l
    tensor := J.tensor
    project := J.project
    highest := J.highest
    pos := pos
    neg := neg
    N := N
    includeType := left
    variation := right
    projected := δ
    natural := fun z ↦ eq _ _ (hd z)
    intertwines := hT
    forward := hp
    opposite := hn
    atOne := atOne
    compactEvaluation := fun Y v ↦ (ev _).trans (J.variation_evaluation φ Y v)
    product := J.product }⟩

end IntervalRepresentation
end ClassicalFPP.UnitaryBlockDatum
