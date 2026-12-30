import AlgebraicFPP.UnitaryWallSum
import AlgebraicFPP.UnitaryAngularReflection

/-! The tempered sign generators on the sum of the lowest-type constituents. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 5320
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open UnitaryBlockDatum SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace UnitaryMatrixCoordinates

/-- The sum of the selected simple images, with its involutions,
angular lines and full commutant, for the standard unitary series. -/
theorem exists_tempered_image (std : C.IsStandard) (hd : d.IsValid) :
    ∃ T : C.TemperedInduction d, T.image = F.wallSum d := by
  choose i π h using fun (Y : Representations.{0} P) (hY : C.PacketMember d Y) ↦
    hY.retract_wallSum std hd
  refine ⟨⟨F.wallSum d,i,π,h,F.wallOperator d,wallSum_generated std hd,
    fun s _ ↦ wallSum_once std hd s,fun _ ↦ angularReflection,?_⟩,rfl⟩
  intro s hs k
  let τ := F.compactType (d.orient s).lowestWeight hs.2.2.2.2.2.2
  let σ := ((d.orient s).block k.val).shape
  let Y := F.wallSum d
  have hm : τ.OccursOnce Y.coaction := wallSum_once std hd s
  letI := τ.isotypic_nontrivial_of_occurs Y.coaction hm.occurs
  obtain ⟨v,hv⟩ := exists_ne (0 : τ.isotypic Y.coaction)
  have hn : v.val ≠ 0 := fun e ↦ hv (Subtype.ext e)
  obtain ⟨f,hf⟩ := angularReflection_vector σ v.val
  refine ⟨f,?_,?_,?_⟩
  · exact hf.symm ▸ hn
  · exact hf.symm ▸ v.property
  change linearMap (F.wallOperator d k) (f (angularReflection.vector σ)) =
    f (angularReflection.A 0 *ᵥ angularReflection.vector σ)
  rw [angularReflection.angular,map_smul,hf]
  exact wallSum_scalar std hd s k v.val v.property

theorem tempered_of_standard (std : C.IsStandard) (hd : d.IsValid) :
    Nonempty (C.TemperedInduction d) := by
  obtain ⟨T,_⟩ := exists_tempered_image std hd
  exact ⟨T⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
