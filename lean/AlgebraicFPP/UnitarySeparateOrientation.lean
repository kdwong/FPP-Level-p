import AlgebraicFPP.UnitaryWallCharacters
import AlgebraicFPP.UnitaryBlockMiddle
import AlgebraicFPP.CompactTypeExactImage
import AlgebraicFPP.UnitarySingularReversal

/-! A separating submodule in the full cohomologically induced representation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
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

/-- To isolate a constituent at a particular wall character, take the
image of induction from the cyclic submodule of its angular vector.
Every minimum type in this image has the same wall character. -/
theorem separate_orientation (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (s : Fin d.length → Bool)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} P} (hX : X.IsIrreducible)
    (hs : Representations.IsSubquotient X (Q.induceBlock Z))
    (ho : (F.compactType (d.orient s).lowestWeight
      (d.orient_valid hd s).2.2.2.2.2.2).Occurs X.coaction) :
    ∃ (N : Representations.{0} P) (a : N ⟶ Q.induceBlock Z),
      Function.Injective (linearMap a) ∧ Representations.IsSubquotient X N ∧
      ∀ t : Fin d.length → Bool,
        (F.compactType (d.orient t).lowestWeight
          (d.orient_valid hd t).2.2.2.2.2.2).Occurs N.coaction → d.atWalls s = d.atWalls t := by
  let R₀ := Q.leviPairPresentation
  letI := R₀.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap R₀.injective
  let χ (x : Q.levi) := (d.orient s).angularTrace 0 (C.lie x.val)
  let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
  have hz (b : Fin d.length → Bool) : (Q.withOrientations b).HasHeightScalar Z :=
    (Q.withOrientations b).principal_height (d.orient_valid hd b) Z
      (Q.principal_withOrientations b Z hZ)
  obtain ⟨v,hv,h⟩ := (Q.withOrientations s).block_occurrence_angular hc
    (d.orient_valid hd s) (hz s) hs ho
  have hu (w : Z.V) (hw : Z.CompactEigen χ w) : ∃ c : ℂ, w = c • v :=
    Q.angular_proportional (d.orient_valid hd s) hZ hv h hw
  obtain ⟨U,W,i,q,e,hE,hi,hq,hc₀,hv₀⟩ := cyclic_filtration (Z := Z)
    Q.connected R₀.linearReductivity χ v hu
  have hn : ¬τ.Occurs (Q.induceBlock W).coaction := by
    intro hτ
    have hs' : Representations.IsSubquotient (Q.induceBlock W) (Q.induceBlock W) :=
      ⟨_,𝟙 _,𝟙 _,fun _ _ e ↦ e,fun y ↦ ⟨y,rfl⟩⟩
    obtain ⟨w,hw,hw'⟩ := (Q.withOrientations s).block_occurrence_angular hc
      (d.orient_valid hd s) ((hz s).quotient q hq) hs' hτ
    exact hw (hv₀ w hw')
  obtain ⟨f,g',he⟩ := Q.block_exact_middle (ShortComplex.mk i q e) hE
  obtain ⟨N,a,ha,hsub,hu'⟩ := separate_by_exact f g' he hX hs τ ho hn
  refine ⟨N,a,ha,hsub,?_⟩
  intro t ht
  obtain ⟨w,hw,hw'⟩ := (Q.withOrientations t).block_occurrence_angular hc
    (d.orient_valid hd t) ((hz t).submodule i hi) hu' ht
  have hw₀ : linearMap i w ≠ 0 := fun he ↦ hw (hi (he.trans (map_zero _).symm))
  funext k
  by_contra hne
  obtain ⟨l,hl⟩ := k.property.2
  have hzero : ¬ ∀ j, 0 < (d.block k.val).exponent j := fun hp ↦ (hp l).ne' hl
  exact Q.angular_singular_obstruction k.val hd k.property.1
    (show s k.val ≠ t k.val from hne) (d.orient_valid hd t)
    hzero hZ h (hw'.map i) hw₀ (hc₀ w)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
