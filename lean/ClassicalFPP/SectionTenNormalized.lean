import ClassicalFPP.SectionTenRadical
import ClassicalFPP.SectionTenZuckerman
import SharedGK.Comparison.CanonicalLie

/-! The covering comparison for normalized right cohomological induction. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {U V : LieSubalgebra ℂ g} {h : J.Stable U} {h' : J'.Stable U}
  {l : J.Stable V} {l' : J'.Stable V} {d : h.Projection l} {d' : h'.Projection l'}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}

/-- The normalized pullbacks to the parabolic have the same group and
Lie algebra actions on the given vector space. -/
def normalizedInflationIso (q : J'.CompactMap J) (e : d.π = d'.π) :
    d.normalizedInflation ⋙ (onStable q h h').restrict ≅
      (onStable q l l').restrict ⋙ d'.normalizedInflation := by
  refine NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    ?_ ?_) (fun _ ↦ GK.hom_ext rfl)
  · intro k v
    refine (d.normalizedInflation_compactAction X (q.hom k) v).trans ?_
    refine Eq.trans ?_ (d'.normalizedInflation_compactAction
      ((onStable q l l').restrict.obj X) k v).symm
    rw [radical_det q e k]
    rfl
  intro Y v
  refine (d.normalizedInflation_lieAction X Y v).trans ?_
  refine Eq.trans ?_ (d'.normalizedInflation_lieAction
    ((onStable q l l').restrict.obj X) Y v).symm
  rw [radical_trace e, e]
  rfl

/-- Compose natural identifications for two successive functors. -/
private def composeSquares {C D F₀ C' D' E' : Type*}
    [Category* C] [Category* D] [Category* F₀] [Category* C'] [Category* D'] [Category* E']
    {A : C ⥤ C'} {B : D ⥤ D'} {T : F₀ ⥤ E'}
    {F : C ⥤ D} {G : D ⥤ F₀} {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (f : F ⋙ B ≅ A ⋙ F') (g : G ⋙ T ≅ B ⋙ G') :
    (F ⋙ G) ⋙ T ≅ A ⋙ F' ⋙ G' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F g ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f G' ≪≫
    Functor.associator _ _ _

variable {q : J'.CompactMap J}

def CentralQuotient.normalized (c : CentralQuotient q) (e : d.π = d'.π) :
    d.normalizedCoinduction ⋙ q.restrict ≅
      (onStable q l l').restrict ⋙ d'.normalizedCoinduction :=
  composeSquares (normalizedInflationIso q e) (c.coinduction h h')

/-- Lemma 10.1, comparison of the actual functors, natural in the
Levi module. This holds in every degree. -/
def CoverSquare.induction (w : CoverSquare r s p q) (e : d.π = d'.π) (n : ℕ) :
    r.rightCohomologicalInduction d n ⋙ p.restrict ≅
      (onStable q l l').restrict ⋙ s.rightCohomologicalInduction d' n :=
  composeSquares (w.levi.normalized e) (w.derived n)

end ClassicalFPP.SectionTen
