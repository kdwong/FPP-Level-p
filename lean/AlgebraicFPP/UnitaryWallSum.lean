import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Exact
import AlgebraicFPP.UnitaryWallModules
import AlgebraicFPP.FiniteSummandCommutant
import AlgebraicFPP.FiniteSummandMultiplicity
import AlgebraicFPP.Symplectic.UnitaryCommutant

/-! Sign operators, compact multiplicity and the joint commutant on the sum of simple images. -/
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

/-- The finite direct sum of the distinct labelled simple images. -/
abbrev UnitarySignatureContext.wallSum (F : UnitarySignatureContext P p q)
    (d : UnitaryBlockDatum p q) : Representations.{0} P := ⨁ F.wallModule d

/-- The sign involution at a singular parallelogram, acting on the
sum of the selected irreducible constituents. -/
abbrev UnitarySignatureContext.wallOperator (F : UnitarySignatureContext P p q)
    (d : UnitaryBlockDatum p q) (k : d.Wall) : F.wallSum d ⟶ F.wallSum d :=
  onSummands (F.wallModule d) (d.wallScalar k)

namespace UnitaryMatrixCoordinates

theorem wallSum_generated (std : C.IsStandard) (hd : d.IsValid) :
    GeneratesCommutant (F.wallOperator d) := by
  have hs (t) : (F.wallModule d t).IsIrreducible :=
    F.irreducible _ (d.orient_valid hd (d.wallExtension t))
  refine generates_of_separating_summands (F.wallModule d) d.wallScalar d.wallScalar_separates
    hs (wallModule_distinct std hd) ?_
  intro t f
  have hm := lowest_once_of_standard std (d.orient_valid hd (d.wallExtension t))
  exact hm.endomorphism (hs t) f

theorem wallSum_once (std : C.IsStandard) (hd : d.IsValid)
    (s : Fin d.length → Bool) :
    (F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2).OccursOnce
      (F.wallSum d).coaction := by
  obtain ⟨hm,hu⟩ := wallModule_occurrences std hd s
  exact occursOnce_of_unique_summand (F.wallModule d) _ (d.atWalls s) hm hu

/-- Each member of the packet is a direct summand of the common
sum. -/
theorem PacketMember.retract_wallSum (h : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) :
    ∃ (i : X ⟶ F.wallSum d) (q : F.wallSum d ⟶ X), i ≫ q = 𝟙 X := by
  obtain ⟨t,⟨e⟩⟩ := h.iso_wallModule std hd
  let L := F.wallModule d
  refine ⟨e.hom ≫ biproduct.ι L t,biproduct.π L t ≫ e.inv,?_⟩
  rw [Category.assoc,← Category.assoc (biproduct.ι L t),biproduct.ι_π_self,
    Category.id_comp,Iso.hom_inv_id]

/-- The joint signs on the full isotypic subspace, in terms of
the orientations of its block parameter. -/
theorem wallSum_scalar (std : C.IsStandard) (hd : d.IsValid)
    (s : Fin d.length → Bool) (k : d.Wall) :
    let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
    ∀ y ∈ τ.isotypic (F.wallSum d).coaction,
      linearMap (F.wallOperator d k) y =
        WallReflection.eigenvalue ((d.orient s).block k.val).shape • y := by
  let L := F.wallModule d
  let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
  let i := d.atWalls s
  have hi : Function.Injective (linearMap (biproduct.ι L i)) :=
    Langlands.HarishChandra.GK.injective (biproduct.ι L i)
  have ho : τ.Occurs (L i).coaction := (wallModule_occurrences std hd s).1.occurs
  have hm : τ.OccursOnce (F.wallSum d).coaction := wallSum_once std hd s
  intro _ y hy
  obtain ⟨x,rfl⟩ := isotypic_le_inclusion _ hi τ ho hm hy
  rw [← d.wallScalar_atWalls]
  exact LinearMap.congr_fun (congrArg linearMap (ι_onSummands L (d.wallScalar k) i)) x

end UnitaryMatrixCoordinates

end ClassicalFPP
