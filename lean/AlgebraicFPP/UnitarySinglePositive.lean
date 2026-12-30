import AlgebraicFPP.UnitarySingleAngular
import AlgebraicFPP.CompactEigenLift

/-! The prescribed lowest type gives a positive angular line. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)

/-- The prescribed positive lowest type supplies the angular line in
the given representation, with the same choice of invariant form. -/
theorem single_positive_line (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (h : d.length = 1)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hp : F.PositiveOn d H d.lowestWeight) :
    ∃ v, (F.representation d).CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x)) v ∧
      0 < (H.toForm v v).re := by
  obtain ⟨hμ,ho,hp⟩ := hp
  let τ := F.compactType d.lowestWeight hμ
  let X := F.representation d
  letI := τ.action
  letI := X.coaction
  let ρ := RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)
  obtain ⟨v,hv,he⟩ := single_angular_type hc hd h
  obtain ⟨f,hf⟩ := ho
  have hm (T : K) (w : Fin τ.dim → ℂ) :
      X.action (P.inclusion T) (f w) = f (ρ T w) := by
    rw [X.differential]
    exact differential_natural T f w
  have hn : f v ≠ 0 := by
    intro hz
    have hs (T : K) (u : Fin τ.dim → ℂ) (hu : u ∈ LinearMap.ker f.toLinearMap) :
        ρ T u ∈ LinearMap.ker f.toLinearMap := by
      change f u = 0 at hu
      change f (ρ T u) = 0
      rw [← hm,hu,map_zero]
    have hker := C.compact_generates τ v hv (LinearMap.ker f.toLinearMap) hz hs
    exact hf (LinearMap.ext fun u ↦ hker u)
  have ht : f v ∈ τ.isotypic X.coaction := by
    unfold CompactType.isotypic
    exact (le_iSup (fun g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) X.V ↦
      LinearMap.range g.toLinearMap) f) ⟨v,rfl⟩
  refine ⟨f v,?_,hp _ ht hn⟩
  rintro _ ⟨T,rfl⟩
  change X.action (P.inclusion T) (f v) = d.angularTrace 0 (C.compactMatrixMap T) • f v
  rw [hm]
  have e : ρ T v = d.angularTrace 0 (C.compactMatrixMap T) • v := he T
  rw [e,map_smul]

end UnitaryMatrixCoordinates

end ClassicalFPP
