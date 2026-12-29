import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.RationalActionCoinvariants
import SharedGK.Normalization.Normalization
import ClassicalFPP.PairKernels
import ClassicalFPP.PairTensor

/-! The Levi pair of nilradical coinvariants and the adjunction
between these coinvariants and parabolic inflation. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation "j" => LieSubalgebra.inclusion Q.levi_le_parabolic
set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
set_option hygiene false in
local notation "C" => Representations.{u} Q.parabolicPair

theorem parabolicLevi_inclusion :
    (j).comp Q.leviPair.inclusion = Q.parabolicPair.inclusion := by
  ext D
  exact DFunLike.congr_fun (Q.levi_inclusion.trans Q.parabolic_inclusion.symm) D

theorem parabolicLevi_adjoint :
    ((j).toLinearMap.rTensor B).comp Q.leviPair.adjoint.coact =
      Q.parabolicPair.adjoint.coact.comp (j).toLinearMap :=
  coact_inclusion _ _ Q.ambientPair.adjoint.coact (j).toLinearMap
    Q.q.incl.toLinearMap Subtype.val_injective Q.levi_adjoint Q.parabolic_adjoint

private abbrev leviRes : C ⥤ L :=
  restrictLieFunctor (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint

local notation:max "Y" X:arg => (Q.leviRes).obj X
local notation:max "ρ" X:arg => ((X).action.comp (i)).toLinearMap
local notation:max "S" X:arg => actionCoinvariantRelations (ρ X)

theorem parabolicRadical_adjoint :
    ((i).toLinearMap.rTensor B).comp Q.radicalCoaction.coact =
      Q.parabolicPair.adjoint.coact.comp (i).toLinearMap :=
  coact_inclusion _ _ Q.ambientPair.adjoint.coact (i).toLinearMap
    Q.q.incl.toLinearMap Subtype.val_injective Q.radical_adjoint Q.parabolic_adjoint

private theorem radicalAction_atPoint (X : C) (p : B →ₐ[ℂ] ℂ) (x : Q.u) (v : X.V) :
    atPoint p X.coaction (ρ X x v) =
      ρ X (atPoint p Q.radicalCoaction x) (atPoint p X.coaction v) := by
  change atPoint p X.coaction (X.action ((i) x) v) =
    X.action ((i) (atPoint p Q.radicalCoaction x)) (atPoint p X.coaction v)
  exact (X.atPoint_action p ((i) x) v).trans
    (congrArg (fun z ↦ X.action z (atPoint p X.coaction v))
      (atPoint_natural p (i).toLinearMap Q.parabolicRadical_adjoint x))

variable (hB : AlgebraicPointsSeparate B)

private def radicalActionStableSubmodule (X : C) : (Y X).StableSubmodule := by
  let _ := (Y X).coaction
  have e : (Y X).coaction = X.coaction :=
    inflate_coaction (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint X
  refine ⟨rationalActionCoinvariantSubcomodule Q.radicalCoaction (Y X).coaction (ρ X) hB
    (by rw [e]; exact Q.radicalAction_atPoint X), ?_⟩
  intro l v hv
  change v ∈ S X at hv
  change X.action ((j) l) v ∈ S X
  induction hv using Submodule.iSup_induction' with
  | zero =>
    exact ((X.action ((j) l)).map_zero).symm ▸ (S X).zero_mem
  | add a b _ _ ha hb =>
    exact ((X.action ((j) l)).map_add a b).symm ▸ (S X).add_mem ha hb
  | mem x v hv =>
    obtain ⟨w, rfl⟩ := hv
    have hb : ⁅(j) l, (i) x⁆ = (i) (Q.radicalAction ((j) l) x) :=
      Subtype.ext (Q.radical_lie ((j) l) x).symm
    have hcomm := LinearMap.congr_fun (X.action.map_lie ((j) l) ((i) x)) w
    change X.action ⁅(j) l, (i) x⁆ w =
      X.action ((j) l) (X.action ((i) x) w) - X.action ((i) x) (X.action ((j) l) w) at hcomm
    have hgen (a : Q.u) (b : X.V) : X.action ((i) a) b ∈ S X :=
      Submodule.mem_iSup_of_mem a (show X.action ((i) a) b ∈ ((ρ X) a).range from ⟨b, rfl⟩)
    rw [show ρ X x w = X.action ((i) x) w from rfl, eq_add_of_sub_eq hcomm.symm, hb]
    exact (S X).add_mem (hgen _ _) (hgen _ _)

/-- The Levi pair on the quotient by the positive-nilradical action. -/
abbrev parabolicRadicalCoinvariants (X : C) : L :=
  (Q.radicalActionStableSubmodule hB X).quotientGK

local notation "J" => Q.parabolicRadicalCoinvariants hB

private abbrev coinvariantProjection (X : C) : Y X ⟶ J X :=
  ofMap (Q.radicalActionStableSubmodule hB X).projection
    (Q.radicalActionStableSubmodule hB X).projection_intertwines

private theorem coinvariantProjection_surjective (X : C) :
    Function.Surjective (linearMap (Q.coinvariantProjection hB X)) :=
  (S X).mkQ_surjective

private theorem coinvariantProjection_action (X : C) (x : Q.q) (v : X.V) :
    linearMap (Q.coinvariantProjection hB X) (X.action x v) =
      (J X).action (Q.projection x) (linearMap (Q.coinvariantProjection hB X) v) := by
  let w := x - (j) (Q.projection x)
  have hproj : Q.projection w = 0 := by
    rw [map_sub, Q.projection_levis, sub_self]
  let z : Q.u := ⟨(w : 𝔤), (Q.projection_kernel w).mp hproj⟩
  let p := linearMap (Q.coinvariantProjection hB X)
  have hz : (i) z = w := Subtype.ext rfl
  have he : p (X.action w v) = 0 := by
    rw [← hz]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_iSup_of_mem z (show X.action ((i) z) v ∈ ((ρ X) z).range from ⟨v, rfl⟩))
  have hv : x = (j) (Q.projection x) + w := by dsimp [w]; abel
  have h₁ := (morphism_intertwines (Q.coinvariantProjection hB X)).1 (Q.projection x) v
  calc
    p (X.action x v) = p (X.action ((j) (Q.projection x)) v) + p (X.action w v) := by
      nth_rw 1 [hv]
      rw [map_add, LinearMap.add_apply]
      exact p.map_add _ _
    _ = (J X).action (Q.projection x) (p v) := by rw [he, add_zero] <;> exact h₁

local notation "Infl" => Q.parabolicInflationFunctor

private def coinvariantInflationUnit (X : C) : X ⟶ (Infl).obj (J X) := by
  let π : X.V →ₗ[ℂ] (J X).V := linearMap (Q.coinvariantProjection hB X)
  exact ofMap π
    ⟨Q.coinvariantProjection_action hB X, by
      simpa only [parabolicInflationFunctor, leviRes, restrictLieFunctor_coact] using
        (morphism_intertwines (Q.coinvariantProjection hB X)).2⟩

set_option maxHeartbeats 600000 in
private def coinvariantHomEquiv (X : C) (T : L) : (J X ⟶ T) ≃ (X ⟶ (Infl).obj T) where
  toFun f := Q.coinvariantInflationUnit hB X ≫ (Infl).map f
  invFun f := by
    let p := Q.coinvariantProjection hB X
    let F := linearMap f
    have hk : S X ≤ F.ker := by
      refine iSup_le fun z _ hz ↦ ?_
      obtain ⟨v, rfl⟩ := hz
      have hzero : Q.projection ((i) z) = 0 := (Q.projection_kernel _).mpr z.property
      apply LinearMap.mem_ker.mpr
      change F (X.action ((i) z) v) = 0
      calc
        _ = T.action (Q.projection ((i) z)) (F v) := (morphism_intertwines f).1 ((i) z) v
        _ = 0 := by rw [hzero, map_zero, LinearMap.zero_apply]
    let G := (S X).liftQ F hk
    have hGF : G.comp (linearMap p) = F := rfl
    have hF : (Y X).Intertwines T F := by
      refine ⟨fun z v ↦ ?_, by
        simpa only [parabolicInflationFunctor, leviRes, restrictLieFunctor_coact] using
          (morphism_intertwines f).2⟩
      have h := (morphism_intertwines f).1 ((j) z) v
      change F (X.action ((j) z) v) = T.action (Q.projection ((j) z)) (F v) at h
      rw [Q.projection_levis] at h
      exact h
    exact ofMap G (intertwines_of_comp_surjective (morphism_intertwines p)
      (Q.coinvariantProjection_surjective hB X) (hGF ▸ hF))
  left_inv f := by
    apply hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := Q.coinvariantProjection_surjective hB X v
    rfl
  right_inv f := hom_ext rfl

private theorem coinvariantHomEquiv_natural (X : C) (T T' : L)
    (g : T ⟶ T') (f : J X ⟶ T) :
    Q.coinvariantHomEquiv hB X T' (f ≫ g) =
      Q.coinvariantHomEquiv hB X T f ≫ (Infl).map g := by
  change Q.coinvariantInflationUnit hB X ≫ (Infl).map (f ≫ g) =
    (Q.coinvariantInflationUnit hB X ≫ (Infl).map f) ≫ (Infl).map g
  rw [(Infl).map_comp, Category.assoc]

/-- Taking the positive-nilradical coinvariants is functorial on parabolic pairs. -/
def parabolicRadicalCoinvariantFunctor : C ⥤ L :=
  Adjunction.leftAdjointOfEquiv (Q.coinvariantHomEquiv hB) (Q.coinvariantHomEquiv_natural hB)

/-- Positive-nilradical coinvariants are left adjoint to inflation from the Levi. -/
def parabolicRadicalCoinvariantAdjunction :
    Q.parabolicRadicalCoinvariantFunctor hB ⊣ (Infl) :=
  Adjunction.adjunctionOfEquivLeft (Q.coinvariantHomEquiv hB) (Q.coinvariantHomEquiv_natural hB)

end ClassicalFPP.ProperThetaStableParabolic
