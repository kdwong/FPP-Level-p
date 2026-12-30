import AlgebraicFPP.StarDeterminantSeries
import AlgebraicFPP.StarOrderedCharacter
import ClassicalFPP.SectionEightDeterminantSites

/-! The ordinary support of a simple module containing a determinant type. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- A simple module with real infinitesimal character containing the
compact character of exponent $t/2$ is the distinguished constituent
of a normalized minimal series. The ordering, positivity and infinitesimal
character of the exponents are conclusions. -/
theorem star_determinant_support (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {U : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : U.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ x : Fin (r+1) → ℝ, Antitone x ∧ (∀ i, 0 ≤ x i) ∧
      T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
        Λ.centralCharacter ∧
      ∃ S : Representations.{0} P.pairCoordinates,
        C.IsDeterminantSeries hd K hP hr t x μ S ∧ μ.OccursOnce S.coaction ∧
        X.obj.IsSubquotient S ∧
        ∀ M : HC.{0} R.pair, Simple M → M.obj.IsSubquotient S →
          μ.Occurs (inCoordinates R M).coaction → Nonempty (M ≅ X) := by
  have W := determinant_longest (n := n) (by omega) ht
  have hocc := (μ.occurs_iff_containsType (Y)).mp ho
  obtain ⟨x,hx,hn,hc⟩ := star_ordered_character C K hK hP Λ hχ hocc hw W T hd hδ hr
  have he : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter := by
    letI : Nontrivial X.obj.V := ((inCoordinates_simple R X).mp hX).1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
    exact AlgHom.ext fun a ↦ smul_left_injective ℂ hv ((hc a v).symm.trans (hχ a v))
  obtain ⟨S,hS,hs,J,hJ,hq,_,_,_,hu⟩ :=
    star_determinant_constituent T hd K hK hP hr hδ ht hw x
  obtain ⟨e⟩ := hu X hX ho hc
  refine ⟨x,hx,hn,he,S,hS,hs,?_,?_⟩
  · obtain ⟨Z,i,q,hi,hq⟩ := hq
    let f : X.obj ≅ J.obj := (harishChandra R.pair).ι.mapIso e
    haveI : Epi q := hq
    exact ⟨Z,i,q ≫ f.inv,hi,inferInstance⟩
  intro M hM hm hμ
  obtain ⟨a⟩ := hu M hM hμ
    (C.determinant_subquotient_character hd T hδ hK K hP hr hS (J := M) hm)
  exact ⟨a ≪≫ e.symm⟩

end ClassicalFPP.ABPTV
