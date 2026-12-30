import ClassicalFPP.SectionFourOrdinaryFlagPlaneBlocks
import ClassicalFPP.SectionFourOrdinaryProjectivePlaneEvaluation
import ClassicalFPP.SectionFourPlaneProductStringEquiv
import ClassicalFPP.OrdinaryDiscretePlaneTensorForm
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.ComplexPointHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedActionReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-! The real compact action on the full inducing coefficient for
the central ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Representation
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "Cᵣ" => WithConv (O₀ →ₐ[ℝ] ℝ)
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "Iplanes" => LinearLeviPlaneIndices F
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "B" => centralOrdinaryRealPlaneCompactBlocks hs hpos η hη hlen hform
local notation "W" => (kFiniteVectors (planeProductCompactAction (I := Iplanes))).toSubmodule

private theorem mem_kFiniteVectors_scalarCharacterTwist_iff {K V : Type*} [Group K]
    [AddCommGroup V] [Module ℂ V] (χ : K →* ℂˣ) (ρ : Representation ℂ K V) (v : V) :
    v ∈ kFiniteVectors (scalarCharacterTwist χ ρ) ↔ v ∈ kFiniteVectors ρ := by
  constructor
  · rintro ⟨S, hv, hS⟩
    let S' : Subrepresentation ρ :=
      ⟨S.toSubmodule, fun k x hx ↦ by
        have h := S.toSubmodule.smul_mem (↑((χ k)⁻¹) : ℂ) (S.apply_mem_toSubmodule k hx)
        change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k x) ∈ S.toSubmodule at h
        rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
    exact ⟨S', hv, hS⟩
  · rintro ⟨S, hv, hS⟩
    let S' : Subrepresentation (scalarCharacterTwist χ ρ) :=
      ⟨S.toSubmodule, fun k _ hx ↦ S.toSubmodule.smul_mem (χ k : ℂ) (S.apply_mem_toSubmodule k hx)⟩
    exact ⟨S', hv, hS⟩

variable (S : Finset (centralOrdinaryLineIndices (n := n) s))

local notation "χ" => (evaluateGroupLike (centralOrdinarySubsetSign s hs S)).comp (complexPointHom O₀)

/-- The actual compact blocks act on the product coefficient with the
sign character of the prescribed sign lines. -/
def centralOrdinaryProjectiveCompactAction : Representation ℂ Cᵣ (planeProductFunctions Iplanes) :=
  scalarCharacterTwist χ (planeProductCompactAction.comp (B))

/-- Compact finiteness for the original compact inducing group is exactly
compact finiteness for the full product of the orthogonal plane groups. -/
theorem centralOrdinaryProjectiveCompactFinite (v : planeProductFunctions Iplanes) :
    v ∈ kFiniteVectors (centralOrdinaryProjectiveCompactAction hs hpos η hη hlen hform S) ↔ v ∈ W :=
  (mem_kFiniteVectors_scalarCharacterTwist_iff χ _ v).trans
    (mem_kFiniteVectors_comp_iff_of_surjective _ _
      (centralOrdinaryRealPlaneCompactBlocks_surjective hs hpos η hη hlen hform) v)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) g} [P.Presentation]
  {Z : Representations P}
  {plane : LinearLeviPlaneIndices (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q}) →
    g →ₗ⁅ℂ⁆ planeLie}

/-- At a point in the actual compact intersection the representation
of the actual flag parabolic is the original compact inducing action. -/
theorem centralOrdinaryFlagProjectiveAction_compact
    (J : SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
      O (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (p : centralRealSplitFlagParabolic hs x.val) (a : Cᵣ)
    (hp : p.val.val = centralOriginalOrdinaryCompactPointMatrix s hs ℝ a.ofConv) :
    centralOrdinaryFlagProjectiveAction hs hpos η hη hlen hform J x hx S p =
      centralOrdinaryProjectiveCompactAction hs hpos η hη hlen hform S a := by
  let D := centralOrdinaryFlagFiberBlock hs hpos η hη hlen hform J x hx
  let P := centralOrdinaryFlagPlaneBlocks hs hpos η hη hlen hform J x hx
  have hP : P p = fun q ↦ (B a q).val := by
    funext q
    apply Units.ext
    change (D q.val p).val.submatrix ((C).planeIndex q) ((C).planeIndex q) = _
    rw [centralOrdinaryFlagFiberBlock_compact hs hpos η hη hlen hform J x hx q.val p a.ofConv hp,
      centralOrdinaryRealPlaneCompactBlocks_apply]
    rfl
  have hS : (centralOrdinaryFlagLineSigns hs hpos η hη hlen hform J x hx S p : ℂ) = (χ a : ℂ) := by
    classical
    change (↑((∏ q ∈ S, MatrixNormalization.detSignCharacter.comp (D q.val)) p) : ℂ) =
      complexPoint O₀ a.ofConv (centralOrdinarySubsetSign s hs S : O)
    induction S using Finset.induction_on with
    | empty => simp [centralOrdinarySubsetSign]
    | @insert q S hq ih =>
      have hprod : centralOrdinarySubsetSign s hs (insert q S) =
          centralOrdinaryLineCharacter s hs q * centralOrdinarySubsetSign s hs S :=
        Finset.prod_insert hq
      rw [Finset.prod_insert hq, MonoidHom.mul_apply, Units.val_mul, ih, hprod]
      change (MatrixNormalization.detSignCharacter (D q.val p) : ℂ) *
          complexPoint O₀ a.ofConv (centralOrdinarySubsetSign s hs S : O) =
        complexPoint O₀ a.ofConv ((centralOrdinaryLineCharacter s hs q : O) *
          (centralOrdinarySubsetSign s hs S : O))
      rw [map_mul, centralOrdinaryFlagLineSign_compact hs hpos η hη hlen hform J x hx q p a.ofConv hp]
  change (centralOrdinaryFlagLineSigns hs hpos η hη hlen hform J x hx S p : ℂ) •
      planeProductAction (P p) = (χ a : ℂ) • planeProductAction (fun q ↦ (B a q).val)
  rw [hP, hS]

/-- Tensor multiplication gives the literal compact evaluation of the
prescribed rational coefficient at every real point of the inducing group. -/
def centralOrdinaryProjectiveCompactIntertwiner
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) plane (C).compact
      (centralOrdinarySubsetSign s hs S)) :
    IntertwiningMap ((pointRepresentation Z.coaction).comp (complexPointHom O₀))
      (centralOrdinaryProjectiveCompactAction hs hpos η hη hlen hform S) where
  toLinearMap := ((W).subtype.comp (planeProductStringEquiv (I := Iplanes)).toLinearMap).comp
    R.tensorEquiv.symm.toLinearMap
  isIntertwining' p := by
    apply R.basis.ext
    intro u
    let v (i : Iplanes) := planeDiscreteBasis (u i).1 (u i).2
    let A (i : Iplanes) := atPoint ((complexPoint O₀ p.ofConv).comp ((C).compact i).toAlgHom)
      (planeDiscreteRationalCompact 2 (by decide))
    let pm := B p
    let e := (W).subtype.comp (planeProductStringEquiv (I := Iplanes)).toLinearMap
    have hR := R.compact_basis_as_tensor (fun _ ↦ by decide) (complexPoint O₀ p.ofConv) u
    have hR' : atPoint (complexPoint O₀ p.ofConv) Z.coaction (R.basis u) =
        (χ p : ℂ) • R.tensorEquiv (PiTensorProduct.tprod ℂ (fun i ↦ A i (v i))) := hR
    have hB : R.tensorEquiv.symm (R.basis u) = PiTensorProduct.tprod ℂ v := by
      rw [← R.tensorEquiv_basis u, LinearEquiv.symm_apply_apply]
    change e (R.tensorEquiv.symm (atPoint (complexPoint O₀ p.ofConv) Z.coaction (R.basis u))) =
      (χ p : ℂ) • planeProductAction (fun i ↦ (pm i).val) (e (R.tensorEquiv.symm (R.basis u)))
    rw [hR', map_smul, LinearEquiv.symm_apply_apply, map_smul, hB]
    change (χ p : ℂ) • (planeProductStringEquiv (PiTensorProduct.tprod ℂ _)).val =
      (χ p : ℂ) • planeProductAction (fun i ↦ (pm i).val)
        (planeProductStringEquiv (PiTensorProduct.tprod ℂ v)).val
    rw [planeProductStringEquiv_tprod, planeProductStringEquiv_tprod, planeProductAction_tensor]
    congr 2
    funext i
    change (planeProjectiveStringEquiv (A i (v i))).val =
      planeProjectiveFunctionRepresentation (pm i).val (planeProjectiveStringEquiv (v i)).val
    rw [show pm i = centralOrdinary_realPoint_planeCompactElement hs hpos η hη hlen hform p.ofConv i from
      centralOrdinaryRealPlaneCompactBlocks_apply hs hpos η hη hlen hform p i]
    exact centralOrdinary_realPoint_projectivePlaneAction hs hpos η hη hlen hform p.ofConv i (v i)

/-- This compact intertwining map is injective and its image is the whole
compact-finite coefficient for the actual compact inducing group. -/
theorem centralOrdinaryProjectiveCompactIntertwiner_range
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) plane (C).compact
      (centralOrdinarySubsetSign s hs S)) :
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos η hη hlen hform S R
    Function.Injective a ∧
      ∀ w ∈ kFiniteVectors (centralOrdinaryProjectiveCompactAction hs hpos η hη hlen hform S),
        ∃ z, a z = w := by
  intro a
  let e := R.tensorEquiv.symm.trans (planeProductStringEquiv (I := Iplanes))
  have he (z : Z.V) : a z = (e z).val := rfl
  refine ⟨fun x y h ↦ e.injective (Subtype.ext h), ?_⟩
  intro w hw
  let w' : W := ⟨w, (centralOrdinaryProjectiveCompactFinite hs hpos η hη hlen hform S w).mp hw⟩
  exact ⟨e.symm w', (he _).trans (congrArg Subtype.val (e.apply_symm_apply w'))⟩

end ClassicalFPP.SectionFour
