import AlgebraicFPP.InductionStageHighestCochain
import AlgebraicFPP.UnitaryMatchedAngularLine
import AlgebraicFPP.UnitaryHighestTensorLines
import AlgebraicFPP.UnitaryParabolicEvaluation

/-! The nonzero relative cochain furnished by the angular character. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

open TauCeti.Comodule

/-- The compact highest line tensored with the maximal exterior
line has precisely the character of the normalized inducing vector. -/
theorem angular_cochain (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hZ : Q.HasHeightScalar Z) (hU : Q.IsNormalizedInflation Z U)
    {z : Z.V} (hz : z ≠ 0)
    (hχ : Z.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x.val)) z)
    (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    let E := ⋀[ℂ]^d.inductionDegree Q.stage.compactDirections
    letI := Q.stage.exteriorCompact d.inductionDegree
    letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
    letI := tensor ℂ B E (Fin τ.dim → ℂ)
    letI := (Q.stage.coinduction.obj U).coaction
    ∃ f : Hom ℂ B (E ⊗[ℂ] (Fin τ.dim → ℂ)) (Q.stage.coinduction.obj U).V, f ≠ 0 := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  let E := ⋀[ℂ]^d.inductionDegree Q.stage.compactDirections
  let V := Fin τ.dim → ℂ
  letI := Q.stage.exteriorCompact d.inductionDegree
  letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
  letI := tensor ℂ B E V
  letI := (Q.stage.coinduction.obj U).coaction
  obtain ⟨u,hu,_,he⟩ := Q.exterior_grade d.inductionDegree H hH
  obtain ⟨v,hv,hv'⟩ := Q.restricted_grade hc hd H hH
  have hu₀ := Q.exterior_top_ne_zero H hH hu
  have hv₀ := Q.compact_top_ne_zero hc hd H hH v hv
  have hn : u ⊗ₜ[ℂ] v ≠ 0 := by
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hu₀
    intro h
    have e := congrArg (HighestGrade.contract (E := V) φ) h
    rw [HighestGrade.contract_tmul,hφ,one_smul,map_zero] at e
    exact hv₀ e
  have hu' : HighestGrade (RationalComodule.lieAction (B := B) E H)
      (d.compactSum (fun i ↦ (blockHeight d i : ℂ))) u := by
    rw [Q.stage.exteriorCompact_action]
    exact hu
  let ρ := RationalComodule.lieAction (B := B) (E ⊗[ℂ] V)
  have ht := HighestGrade.compact_tensor hu' hv
  have hcen := Q.height_tangent_central H hH
  have hT (D) : ∃ c : ℂ, ρ D (u ⊗ₜ[ℂ] v) = c • (u ⊗ₜ[ℂ] v) :=
    HighestGrade.scalar_of_central (V := E ⊗[ℂ] V) (H := H)
      (v := u ⊗ₜ[ℂ] v) ρ ht D (hcen D)
  have hdiag (D) (b : (I) → ℂ) (hb : C.lie (Q.ambientPair.inclusion D) = diagonal b) :
      ρ D (u ⊗ₜ[ℂ] v) = (d.angularTrace 0 (diagonal b) + d.radicalSum b) • (u ⊗ₜ[ℂ] v) := by
    change coactComponent (tangentFunctional B D) (u ⊗ₜ[ℂ] v) = _
    rw [differential_tensor D,← d.lowest_diagonal_identity hd b]
    change RationalComodule.lieAction (B := B) E D u ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] RationalComodule.lieAction (B := B) V D v = _
    rw [Q.stage.exteriorCompact_action,he D b hb,hv' D b hb]
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]
  obtain ⟨w,hw,hw'⟩ := Q.match_angular_line Z U hU hz hχ ρ (u ⊗ₜ[ℂ] v) hT hdiag
  exact Q.stage.highest_cochain U Q.connected (Q.normalized_evaluation_onto Z U hZ hU)
    H hcen (V := E ⊗[ℂ] V) (v := u ⊗ₜ[ℂ] v) ht hn w hw hw'

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
