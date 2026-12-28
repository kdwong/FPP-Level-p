import ClassicalFPP.FirstQuadrantResolvingTruncation
import ClassicalFPP.ParabolicNilradicalCounit
import ClassicalFPP.CompactTypeSubquotientTransfer
import ClassicalFPP.CompactTypeTransport
import ClassicalFPP.ExactCompactMultiplicities

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

set_option hygiene false in
local notation "A" => Representations.{u} P.pairCoordinates
set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
local notation "s" => ComplexShape.up ℕ
local notation "F" => restrictCompactFunctor Q.compactPairRestriction ⋙ Q.nilradicalComplexAtLeviFunctor hB
local notation "DF" => (F).mapHomologicalComplex (s)

attribute [local instance] Representations.hasTotal_natCochain

/-- The total nilradical cochains of a complex of ambient joint modules. -/
abbrev resolvingNilradicalTotalFunctor :
    CochainComplex A ℕ ⥤ CochainComplex L ℕ :=
  (DF) ⋙ HomologicalComplex₂.totalFunctor L (s) (s) (s)

local notation "G" => Q.resolvingNilradicalTotalFunctor hB

/-- The total cohomology of a complex concentrated in one resolving degree
is ordinary nilradical cohomology with the corresponding shift. -/
def resolvingNilradicalTotalSingle_homologyIso (M : A) (n q : ℕ) :
    ((G).obj ((HomologicalComplex.single A (s) n).obj M)).homology (n + q) ≅
      Q.nilradicalCohomology hB M q := by
  let V := (HomologicalComplex.single A (s) n).obj M
  let K := (DF).obj V
  have hzero (i j : ℕ) (hi : i ≠ n) : IsZero ((K.X i).X j) :=
    ((F) ⋙ HomologicalComplex.eval _ _ j).map_isZero
      (HomologicalComplex.isZero_single_obj_X (s) n M i hi)
  let e := (F).mapIso (HomologicalComplex.singleObjXSelf (s) n M)
  exact Representations.totalHomologyIso_singleColumn K n hzero q ≪≫
    HomologicalComplex.homologyMapIso e q ≪≫
    (Classical.choice (Q.nilradicalCohomologyFunctor_obj_iso hB M q)).symm

/-- The total nilradical functor is exact on short exact sequences
of resolving complexes. -/
theorem resolvingNilradicalTotalFunctor_shortExact
    (S : ShortComplex (CochainComplex A ℕ)) (hS : S.ShortExact) :
    (S.map (G)).ShortExact := by
  change ((S.map (DF)).map (HomologicalComplex₂.totalFunctor L (s) (s) (s))).ShortExact
  apply Representations.total_shortExact_of_bidegrees
  intro p q
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (Q.nilradicalComplexFunctor_shortExact hB (S.map (HomologicalComplex.eval _ _ p))
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS p)) q

/-- A surjective quasi-isomorphism of resolving complexes remains
a quasi-isomorphism after taking total nilradical cochains. -/
theorem resolvingNilradicalTotalFunctor_quasiIso_of_epi
    {X Y : CochainComplex A ℕ} (f : X ⟶ Y) [Epi f] [QuasiIso f] :
    QuasiIso ((G).map f) := by
  let S := ShortComplex.kernelSequence f
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (by change Mono (kernel.ι f); infer_instance) (by change Epi f; infer_instance)
  change QuasiIso (HomologicalComplex₂.total.map ((DF).map S.g) (s))
  apply Representations.total_quotient_quasiIso_of_horizontal (S.map (DF))
  · intro p q
    exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (Q.nilradicalComplexFunctor_shortExact hB (S.map (HomologicalComplex.eval _ _ p))
        ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS p)) q
  · intro q
    let E := (F) ⋙ HomologicalComplex.eval _ _ q
    letI : E.PreservesHomology := Q.nilradicalComplexFunctor_eval_preservesHomology hB q
    change QuasiIso ((E.mapHomologicalComplex (s)).map f)
    infer_instance

/-- A cut in the horizontal direction gives a short exact sequence
of total nilradical complexes. -/
def resolvingNilradicalTotalCut (Y : CochainComplex A ℕ) (n : ℕ) :
    ShortComplex (CochainComplex L ℕ) :=
  (resolvingUpperCut Y n).map (G)

theorem resolvingNilradicalTotalCut_shortExact (Y : CochainComplex A ℕ) (n : ℕ) :
    (Q.resolvingNilradicalTotalCut hB Y n).ShortExact :=
  Q.resolvingNilradicalTotalFunctor_shortExact hB _ (resolvingUpperCut_shortExact Y n)

/-- The quotient of the total cut computes the total cohomology of the
nilradical complex on the last resolving cohomology module. -/
def resolvingNilradicalTotalCut_compare (Y : CochainComplex A ℕ) (n : ℕ) :=
  (G).map (resolvingUpperCut_quotientComparison Y n)

instance (Y : CochainComplex A ℕ) (n : ℕ) :
    QuasiIso (Q.resolvingNilradicalTotalCut_compare hB Y n) :=
  Q.resolvingNilradicalTotalFunctor_quasiIso_of_epi hB _

/-- The last quotient of the resolving truncation computes the ordinary
nilradical cohomology of the last horizontal cohomology module. -/
def resolvingNilradicalTotalCut_homologyIso (Y : CochainComplex A ℕ) (n q : ℕ) :
    ((Q.resolvingNilradicalTotalCut hB Y n).X₃).homology (n + 1 + q) ≅
      Q.nilradicalCohomology hB (Y.homology (n + 1)) q := by
  let p := n + 1
  let V := (resolvingUpperTruncation Y p).truncGE (finalCochainEmbedding p)
  let K := (DF).obj V
  have hs (i j : ℕ) (hi : i ≠ p) : IsZero ((K.X i).X j) :=
    ((F) ⋙ HomologicalComplex.eval _ _ j).map_isZero
      (resolvingUpperCut_lowerTruncation_isZero Y n i hi)
  let E := Q.resolvingNilradicalTotalCut_compare hB Y n
  letI : QuasiIso E := inferInstanceAs (QuasiIso (Q.resolvingNilradicalTotalCut_compare hB Y n))
  let I := (F).mapIso (resolvingUpperCut_lowerTruncation_top Y n)
  exact _root_.isoOfQuasiIsoAt E (p + q) ≪≫
    Representations.totalHomologyIso_singleColumn K p hs q ≪≫
    HomologicalComplex.homologyMapIso I q ≪≫
    (Classical.choice (Q.nilradicalCohomologyFunctor_obj_iso hB (Y.homology p) q)).symm

/-- The degree-zero upper truncation has one resolving term, its
degree-zero cohomology module. -/
def resolvingNilradicalTotalDegreeZero_homologyIso (Y : CochainComplex A ℕ) (q : ℕ) :
    ((G).obj (resolvingUpperTruncation Y 0)).homology q ≅
      Q.nilradicalCohomology hB (Y.homology 0) q := by
  let U := resolvingUpperTruncation Y 0
  let K := (DF).obj U
  have hs (i j : ℕ) (hi : i ≠ 0) : IsZero ((K.X i).X j) := by
    apply ((F) ⋙ HomologicalComplex.eval _ _ j).map_isZero
    apply U.isZero_X_of_isStrictlySupported (initialCochainEmbedding 0)
    intro k hk
    have h := k.property
    change k.val = i at hk
    omega
  let e₀ : U.X 0 ≅ Y.homology 0 :=
    resolvingUpperTruncationCycles Y 0 ≪≫ asIso (Y.homologyπ 0)
  have e : (HomologicalComplex₂.total K (s)).homology q ≅ (K.X 0).homology q := by
    simpa only [Nat.zero_add] using Representations.totalHomologyIso_singleColumn K 0 hs q
  exact e ≪≫
    HomologicalComplex.homologyMapIso ((F).mapIso e₀) q ≪≫
    (Classical.choice (Q.nilradicalCohomologyFunctor_obj_iso hB (Y.homology 0) q)).symm

private theorem leviType_absent_of_exact (hred : IsLinearlyReductive.{u} B)
    (τ : LeviCompactType B) (S : ShortComplex L) (hex : S.Exact)
    (h₁ : ¬ τ.Occurs S.X₁.coaction) (h₃ : ¬ τ.Occurs S.X₃.coaction) :
    ¬ τ.Occurs S.X₂.coaction := by
  letI := τ.action
  letI := S.X₁.coaction
  letI := S.X₂.coaction
  letI := S.X₃.coaction
  rintro ⟨f, hf⟩
  let i := toComoduleHom (morphism_intertwines S.f)
  let g := toComoduleHom (morphism_intertwines S.g)
  have hg : g.comp f = 0 := by
    by_contra hne
    exact h₃ ⟨g.comp f, fun h ↦ hne (Hom.ext (LinearMap.congr_fun h))⟩
  have hcomp : Function.Exact i g :=
    LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp hex).symm
  have hmult := compactMultiplicity_exact_at_middle (U := Fin τ.dim → ℂ) hred i g hcomp
  obtain ⟨b, hb⟩ := (hmult f).mp hg
  have hz : b = 0 := by
    by_contra hne
    exact h₁ ⟨b, fun h ↦ hne (Hom.ext (LinearMap.congr_fun h))⟩
  rw [hz, map_zero] at hb
  exact hf (congrArg Hom.toLinearMap hb.symm)

def resolvingNilradicalIso_of_pairIso {Y Z : A} (e : Y ≅ Z) (q : ℕ) :
    Q.nilradicalCohomology hB Y q ≅ Q.nilradicalCohomology hB Z q :=
  Classical.choice (Q.nilradicalCohomologyFunctor_obj_iso hB Y q) ≪≫
    (Q.nilradicalCohomologyFunctor hB q).mapIso e ≪≫
    (Classical.choice (Q.nilradicalCohomologyFunctor_obj_iso hB Z q)).symm

/-- Absence in each indicated horizontal cohomology module implies
absence in the cohomology of the total upper truncation. -/
theorem resolvingNilradicalTotalUpper_type_absent (hred : IsLinearlyReductive.{u} B)
    (τ : LeviCompactType B) (Y : CochainComplex A ℕ) (k m : ℕ) (hkm : k ≤ m)
    (h : ∀ p, p ≤ k → ¬ τ.Occurs
      (Q.nilradicalCohomology hB (Y.homology p) (m - p)).coaction) :
    ¬ τ.Occurs (((G).obj (resolvingUpperTruncation Y k)).homology m).coaction := by
  induction k generalizing Y with
  | zero =>
      exact fun ho ↦ h 0 le_rfl
        ((leviType_occurs_pairIso_iff (Q.resolvingNilradicalTotalDegreeZero_homologyIso hB Y m)
          τ).mp ho)
  | succ k ih =>
      let U := resolvingUpperTruncation Y (k + 1)
      let S := Q.resolvingNilradicalTotalCut hB Y k
      let H := HomologicalComplex.homologyFunctor L (s) m
      let e₀ := resolvingUpperTruncationInclusion Y (k + 1)
      have hL : ¬ τ.Occurs ((H).obj S.X₁).coaction := by
        apply ih U (Nat.le_of_succ_le hkm)
        intro p hp
        have hp' : p ≤ k + 1 := by omega
        letI : QuasiIsoAt e₀ p :=
          HomologicalComplex.quasiIsoAt_ιTruncLE Y (initialCochainEmbedding (k + 1))
            (j := ⟨p, hp'⟩) rfl
        exact fun ho ↦ h p hp' ((leviType_occurs_pairIso_iff
          (Q.resolvingNilradicalIso_of_pairIso hB (asIso (HomologicalComplex.homologyMap e₀ p))
            (m - p)) τ).mp ho)
      have hR : ¬ τ.Occurs ((H).obj S.X₃).coaction := by
        have hm : k + 1 + (m - (k + 1)) = m := by omega
        intro ho
        apply h (k + 1) le_rfl
        have hhom : S.X₃.homology m ≅ S.X₃.homology (k + 1 + (m - (k + 1))) :=
          eqToIso (congrArg (fun i : ℕ ↦ S.X₃.homology i) hm.symm)
        exact (leviType_occurs_pairIso_iff
          (hhom ≪≫ Q.resolvingNilradicalTotalCut_homologyIso hB Y k (m - (k + 1))) τ).mp ho
      exact leviType_absent_of_exact Q hred τ (S.map (H))
        ((Q.resolvingNilradicalTotalCut_shortExact hB Y k).homology_exact₂ m) hL hR

end ClassicalFPP.ProperThetaStableParabolic
