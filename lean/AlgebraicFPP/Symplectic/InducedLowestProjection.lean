import AlgebraicFPP.Symplectic.InducedSelection
import AlgebraicFPP.Symplectic.InducedProjector
import ClassicalFPP.SectionFiveQuaternionicEvaluationDetermines
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! Projection of a lowest compact type to an inducing summand.
The coefficient evaluation is taken before the second induction. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {S T : Representations.{0} P.pairCoordinates} {δ : CompactType A₀}

private theorem lowest_on_summand (j : T ⟶ S) (p : S ⟶ T)
    (h : j ≫ p = 𝟙 T) (hl : D.IsLowest S.coaction δ)
    (ho : δ.Occurs T.coaction) : D.IsLowest T.coaction δ := by
  have hi : Function.Injective (Representations.linearMap j) :=
    (show Function.LeftInverse (Representations.linearMap p) (Representations.linearMap j) from
      fun z ↦ LinearMap.congr_fun (congrArg Representations.linearMap h) z).injective
  obtain ⟨_,χ,hχ,hmin⟩ := hl
  refine ⟨ho,χ,hχ,fun σ ψ hσ hψ ↦ hmin σ ψ ?_ hψ⟩
  letI := T.coaction
  letI := S.coaction
  letI := σ.action
  obtain ⟨g,hg⟩ := hσ
  let a := Representations.toComoduleHom (Representations.morphism_intertwines j)
  refine ⟨a.comp g,fun hz ↦ hg ?_⟩
  apply LinearMap.ext
  intro z
  apply hi
  exact (DFunLike.congr_fun hz z).trans (map_zero a).symm

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {Q : GKCoordinates B l} [Q.Presentation] {Z : Representations.{0} Q}

/-- A lowest type of the full induction is lowest on some simple
inducing summand, including at a singular parameter. -/
theorem select_induced_lowest (hl : D.IsLowest S.coaction δ) (hZ : Z.LocallyFiniteSum)
    (F : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates) (e : S ≅ F.obj Z)
    (ev : ∀ U, (F.obj U).V →ₗ[ℂ] U.V)
    (hn : ∀ {U} (p : Z ⟶ U), (ev U).comp (Representations.linearMap (F.map p)) =
      (Representations.linearMap p).comp (ev Z))
    {W : Type} [AddCommMonoid W] [Module ℂ W] (a : Z.V →ₗ[ℂ] W)
    (hd : CompactEvaluationDetermines S
      (a.comp ((ev Z).comp (Representations.linearMap e.hom)))) :
    ∃ (U : Representations.{0} Q) (j : U ⟶ Z) (p : Z ⟶ U),
      U.IsIrreducible ∧ j ≫ p = 𝟙 U ∧ D.IsLowest (F.obj U).coaction δ := by
  letI := δ.action
  letI := S.coaction
  obtain ⟨f,hf⟩ := hl.1
  have hev : (ev Z).comp ((Representations.linearMap e.hom).comp f.toLinearMap) ≠ 0 := by
    intro he
    apply hf
    have h : f = 0 := by
      apply hd _ δ.action
      intro z
      have hz : ev Z (Representations.linearMap e.hom (f z)) = 0 := LinearMap.congr_fun he z
      change a (ev Z (Representations.linearMap e.hom (f z))) =
        a (ev Z (Representations.linearMap e.hom 0))
      simp only [hz,map_zero]
    rw [h] <;> rfl
  obtain ⟨U,j,p,hi,hp,hu⟩ := hZ.select_induced F e ev hn f.toLinearMap hev
  letI := (F.obj U).coaction
  refine ⟨U,j,p,hi,hp,lowest_on_summand _ _ (QuaternionicRay.induced_split F e j p hp) hl ?_⟩
  let q := Representations.toComoduleHom (Representations.morphism_intertwines (e.hom ≫ F.map p))
  exact ⟨q.comp f,fun h ↦ hu h⟩

end ClassicalFPP.SectionFive
