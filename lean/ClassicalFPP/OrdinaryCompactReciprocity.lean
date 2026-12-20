import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.OrdinaryRationalGenerators
import ClassicalFPP.RationalInductionLift
import ClassicalFPP.RationalFiniteDual

/-! Reciprocity for normalized ordinary induction and its compact multiplicity spaces. -/

noncomputable section

open CategoryTheory TauCeti.Comodule
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : PairModule.{u} L)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "D" => N.parabolicData.parabolic
local notation "P₀" => N.parabolicData.ambientPair
local notation "h₀" => N.parabolicData.ambient_bracket
local notation "r₀" => N.parabolicData.compact.coordinate.toCoalgHom
local notation "r" => (r₀).toLinearMap
local notation "M" => (RationalCoinduction.lieCoinductionFunctor (D) (P₀)
    N.parabolicData.parabolicPair (h₀) N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion).obj (Fibre)
local notation "S" => (M).zuckermanModule (P := P) hP (r)
local notation "d" => EnvelopingCoinduction.action (D) (Fibre).action
local notation "envCounit" => EnvelopingCoinduction.counit (D) (Fibre).action

/-- The composite of the two coinduction counits lifts an intertwiner
from parabolic restriction to the normalized inducing coefficient uniquely. -/
theorem parameterEvaluation_existsUnique_lift (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] (Fibre).V)
    (hf : PairModule.IntertwinesRestriction (D).incl (r) X (Fibre) f) :
    ∃! F : X.V →ₗ[ℂ] (S).V, X.Intertwines (S) F ∧
      (N.parameterEvaluation hP χ Z).comp F = f := by
  let X₀ := PairModule.restrictCompact N.parabolicData.compact X
  have hf₀ : PairModule.IntertwinesRestriction (D).incl LinearMap.id X₀ (Fibre) f := by
    refine ⟨hf.1, ?_⟩
    apply LinearMap.ext
    intro x
    change (Fibre).coact (f x) = TensorProduct.map f LinearMap.id
      (TensorProduct.map LinearMap.id (r) (X.coact x))
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    exact LinearMap.congr_fun hf.2 x
  obtain ⟨G, ⟨hG, hGe⟩, uniqueG⟩ :=
    RationalAdjunction.existsUnique_lift (P := P₀) (Fibre) (h₀) (d) (envCounit) LinearMap.id
      (D).incl X₀ f hf₀ (by
        refine ⟨EnvelopingCoinduction.lift (D) (Fibre).action X₀.action f hf₀.1, ⟨?_, ?_⟩, ?_⟩
        · exact EnvelopingCoinduction.lift_intertwines (D) (Fibre).action X₀.action f hf₀.1
        · exact LinearMap.ext (EnvelopingCoinduction.counit_lift (D) (Fibre).action X₀.action f hf₀.1)
        · intro G' hG'
          exact EnvelopingCoinduction.lift_unique (D) (Fibre).action X₀.action f hf₀.1 hG'.1
            (LinearMap.congr_fun hG'.2))
  have hG₀ : PairModule.IntertwinesRestriction LieHom.id (r) X (M) G := by
    refine ⟨hG.1, ?_⟩
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hG.2 x
    change (M).coact (G x) = TensorProduct.map G LinearMap.id
      (TensorProduct.map LinearMap.id (r) (X.coact x)) at hx
    rwa [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at hx
  obtain ⟨F, ⟨hF, hFe⟩, uniqueF⟩ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).2 X G hG₀
  let e₁ := (M).zuckermanCounit (P := P) hP (r)
  let e₂ := RationalAdjunction.counit (P := P₀) (Fibre) (h₀) (d) (envCounit) LinearMap.id
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · change (e₂.comp e₁).comp F = f
    rw [LinearMap.comp_assoc, show e₁.comp F = G from hFe, hGe]
  · intro F' hF'
    have he₁ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).1
    have hG' : PairModule.IntertwinesRestriction LieHom.id (r) X (M) (e₁.comp F') := by
      refine ⟨fun x v ↦ (congrArg e₁ (hF'.1.1 x v)).trans (he₁.1 x (F' v)), ?_⟩
      rw [← LinearMap.comp_assoc, he₁.2, LinearMap.comp_assoc, hF'.1.2,
        ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
    have hG'' : X₀.Intertwines (M) (e₁.comp F') :=
      (PairModule.restrictCompact_intertwines_iff N.parabolicData.compact X (M) _).mpr hG'
    apply uniqueF F'
    refine ⟨hF'.1, uniqueG _ ⟨hG'', ?_⟩⟩
    have hε := hF'.2
    change (e₂.comp e₁).comp F' = f at hε
    change e₂.comp (e₁.comp F') = f
    rwa [LinearMap.comp_assoc] at hε

/-- A parabolic intertwiner lifts to the normalized induced module with its
prescribed evaluation at the identity. -/
theorem parameterEvaluation_exists_lift (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] (Fibre).V)
    (hf : PairModule.IntertwinesRestriction (D).incl (r) X (Fibre) f) :
    ∃ F : X.V →ₗ[ℂ] (S).V, X.Intertwines (S) F ∧
      (N.parameterEvaluation hP χ Z).comp F = f :=
  (N.parameterEvaluation_existsUnique_lift hP χ Z X f hf).exists

/-- Two presentations of the same normalized algebraic inducing datum
give isomorphic induced modules. The two evaluations are identified by
the identity of the common inducing coefficient. -/
theorem parameterIso_of_equal_inducing_differential (N' : NormalizedData P L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ (D)) (hp : ∀ x, (p x).val = x.val)
    (hr : (r) = N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (hproj : ∀ x, N.parabolicData.projection (p x) = N'.parabolicData.projection x)
    (hd : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1) :
    ∃ E : ((N.parameterFunctor χ hP).obj Z) ≅ ((N'.parameterFunctor χ' hP).obj Z),
      (N'.parameterEvaluation hP χ' Z).comp (PairModule.linearMap E.hom) =
        N.parameterEvaluation hP χ Z := by
  let X := (N.parameterFunctor χ hP).obj Z
  let Y := (N'.parameterFunctor χ' hP).obj Z
  let U := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let V := pairCharacterTwist χ' (N'.inflationFunctor.obj Z)
  let e := N.parameterEvaluation hP χ Z
  let f := N'.parameterEvaluation hP χ' Z
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  have hf := N'.parameterEvaluation_intertwinesRestriction hP χ' Z
  have hW : U.coaction = V.coaction :=
    (N.parameterFibre_coaction_eq χ Z hχ).trans (N'.parameterFibre_coaction_eq χ' Z hχ').symm
  have hco : U.coact = V.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) hW
  have he' : PairModule.IntertwinesRestriction N'.parabolicData.parabolic.incl
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap X V e := by
    refine ⟨fun x v ↦ ?_, ?_⟩
    · change e (X.action x.val v) = V.action x (e v)
      rw [← hp x, N.parameterEvaluation_action, N'.parameterFibre_action, hproj, hd]
    · change V.coact.comp e = (TensorProduct.map e N'.parabolicData.compact.coordinate.toLinearMap).comp X.coact
      rw [← hco, ← hr]
      exact he.2
  have hback : PairModule.IntertwinesRestriction (D).incl r Y U f := by
    refine ⟨fun x v ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := p.surjective x
      change f (Y.action (p y).val v) = U.action (p y) (f v)
      rw [hp y, N'.parameterEvaluation_action, N.parameterFibre_action, hproj, hd]
    · change U.coact.comp f = (TensorProduct.map f (r)).comp Y.coact
      rw [hco, hr]
      exact hf.2
  obtain ⟨j, ⟨hj, hje⟩, _⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z X e he'
  obtain ⟨k, ⟨hk, hke⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z Y f hback
  obtain ⟨_, _, hX⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z X e he
  obtain ⟨_, _, hY⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z Y f hf
  have hkj : k.comp j = LinearMap.id :=
    (hX _ ⟨PairModule.intertwines_comp hk hj, by rw [← LinearMap.comp_assoc, hke, hje]⟩).trans
      (hX _ ⟨PairModule.intertwines_id X, LinearMap.comp_id _⟩).symm
  have hjk : j.comp k = LinearMap.id :=
    (hY _ ⟨PairModule.intertwines_comp hj hk, by rw [← LinearMap.comp_assoc, hje, hke]⟩).trans
      (hY _ ⟨PairModule.intertwines_id Y, LinearMap.comp_id _⟩).symm
  exact ⟨PairModule.isoOfLinearEquiv (LinearEquiv.ofLinearMap j k hjk hkj) hj, hje⟩

/-- An intertwiner on the intermediate Levi induces a unique map with
the prescribed action on ordinary parabolic evaluation. Both maps are
morphisms of algebraic pairs. -/
theorem parameterEvaluation_induce_intertwiner {Z' : PairModule.{u} L} (T : Z ⟶ Z') :
    ∃! F : ((N.parameterFunctor χ hP).obj Z).V →ₗ[ℂ]
        ((N.parameterFunctor χ hP).obj Z').V,
      ((N.parameterFunctor χ hP).obj Z).Intertwines ((N.parameterFunctor χ hP).obj Z') F ∧
      (N.parameterEvaluation hP χ Z').comp F =
        (PairModule.linearMap T).comp (N.parameterEvaluation hP χ Z) := by
  let T₀ := (characterTwistFunctor χ).map (N.inflationFunctor.map T)
  have hT := PairModule.morphism_intertwines T₀
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  let e := N.parameterEvaluation hP χ Z
  let f := PairModule.linearMap T
  apply N.parameterEvaluation_existsUnique_lift hP χ Z' _ (f.comp e)
  refine ⟨fun x v ↦ (congrArg f (he.1 x v)).trans (hT.1 x (e v)), ?_⟩
  change (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coact.comp (f.comp e) =
    (TensorProduct.map (f.comp e) (r)).comp (S).coact
  have hTcompact : (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coact.comp f =
      (TensorProduct.map f (LinearMap.id : B →ₗ[ℂ] B)).comp (Fibre).coact := hT.2
  rw [← LinearMap.comp_assoc, hTcompact, LinearMap.comp_assoc, he.2,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- After ordinary induction in stages, a proposed ambient factor is the
induced rank-one morphism if it has the same action on the specified
parabolic evaluation. -/
theorem parameterEvaluation_intertwiner_eq_of_rankOne
    {Z' : PairModule.{u} L} (T : Z ⟶ Z')
    (A F : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hA : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap A) =
      (PairModule.linearMap T).comp (N.parameterEvaluation hP χ Z))
    (hF : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap F) =
      (PairModule.linearMap T).comp (N.parameterEvaluation hP χ Z)) : A = F := by
  obtain ⟨_, _, huniq⟩ := N.parameterEvaluation_induce_intertwiner hP χ Z T
  apply PairModule.hom_ext
  exact (huniq _ ⟨PairModule.morphism_intertwines A, hA⟩).trans
    (huniq _ ⟨PairModule.morphism_intertwines F, hF⟩).symm

/-- A factor with the prescribed rank-one evaluation is the image of
the local operator under the actual normalized ordinary functor. -/
theorem parameterEvaluation_intertwiner_eq_map
    {Z' : PairModule.{u} L} (T : Z ⟶ Z')
    (A : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hA : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap A) =
      (PairModule.linearMap T).comp (N.parameterEvaluation hP χ Z)) :
    A = (N.parameterFunctor χ hP).map T :=
  N.parameterEvaluation_intertwiner_eq_of_rankOne hP χ Z T A _ hA
    (N.parameterEvaluation_map hP χ Z T)

/-- For two stages identifications, the evaluation formula on the
intermediate coefficient determines the actual ambient factor. -/
theorem parameterEvaluation_staged_factor
    {X Y : PairModule.{u} P} {Z' : PairModule.{u} L}
    (e : X ≅ (N.parameterFunctor χ hP).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ hP).obj Z') (T : Z ⟶ Z') (F : X ⟶ Y)
    (hF : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap (F ≫ e'.hom)) =
      (PairModule.linearMap T).comp ((N.parameterEvaluation hP χ Z).comp (PairModule.linearMap e.hom))) :
    F = e.hom ≫ (N.parameterFunctor χ hP).map T ≫ e'.inv := by
  have hStage : e.inv ≫ F ≫ e'.hom = (N.parameterFunctor χ hP).map T := by
    apply N.parameterEvaluation_intertwiner_eq_map hP χ Z T
    rw [PairModule.linearMap_comp, ← LinearMap.comp_assoc, hF]
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun (congrArg PairModule.linearMap e.inv_hom_id) x
    change PairModule.linearMap e.hom (PairModule.linearMap e.inv x) = x at hx
    exact congrArg (fun u ↦ PairModule.linearMap T (N.parameterEvaluation hP χ Z u)) hx
  calc
    F = e.hom ≫ (e.inv ≫ F ≫ e'.hom) ≫ e'.inv := by simp
    _ = _ := by rw [hStage]

/-- Under the compact identifications preserving the two evaluations,
varying the outer split character leaves the compact map induced by a
fixed morphism of the intermediate coefficients unchanged. -/
theorem parameterEvaluation_inducedMap_compact_naturality
    (χ₀ : PairCharacter N.parabolicData.parabolicPair) {Z' : PairModule.{u} L}
    (T : Z ⟶ Z') (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    let X₀ := (N.parameterFunctor χ₀ hP).obj Z
    let X := (N.parameterFunctor χ hP).obj Z
    let Y₀ := (N.parameterFunctor χ₀ hP).obj Z'
    let Y := (N.parameterFunctor χ hP).obj Z'
    letI := X₀.coaction
    letI := X.coaction
    letI := Y₀.coaction
    letI := Y.coaction
    ∀ (i : Hom ℂ A X₀.V X.V) (j : Hom ℂ A Y₀.V Y.V),
      (∀ x, N.parameterEvaluation hP χ Z (i x) = N.parameterEvaluation hP χ₀ Z x) →
      (∀ y, N.parameterEvaluation hP χ Z' (j y) = N.parameterEvaluation hP χ₀ Z' y) →
      ∀ x, PairModule.linearMap ((N.parameterFunctor χ hP).map T) (i x) =
        j (PairModule.linearMap ((N.parameterFunctor χ₀ hP).map T) x) := by
  intro X₀ X Y₀ Y i j hi hj
  letI := X₀.coaction
  letI := X.coaction
  letI := Y₀.coaction
  letI := Y.coaction
  let F := (N.parameterFunctor χ hP).map T
  let F₀ := (N.parameterFunctor χ₀ hP).map T
  let f : Hom ℂ A X.V Y.V := ⟨PairModule.linearMap F, (PairModule.morphism_intertwines F).2.symm⟩
  let f₀ : Hom ℂ A X₀.V Y₀.V := ⟨PairModule.linearMap F₀, (PairModule.morphism_intertwines F₀).2.symm⟩
  have he : f.comp i = j.comp f₀ := by
    letI : TauCeti.Comodule ℂ B X₀.V := Corestrict (r₀)
    letI := (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coaction
    apply N.parameterEvaluationCompactHom_injective hP χ Z' hspan X₀.coaction
    apply Hom.ext
    intro x
    change N.parameterEvaluation hP χ Z' (PairModule.linearMap F (i x)) =
      N.parameterEvaluation hP χ Z' (j (PairModule.linearMap F₀ x))
    rw [hj]
    calc
      _ = PairModule.linearMap T (N.parameterEvaluation hP χ Z (i x)) :=
        LinearMap.congr_fun (N.parameterEvaluation_map hP χ Z T) (i x)
      _ = PairModule.linearMap T (N.parameterEvaluation hP χ₀ Z x) := congrArg _ (hi x)
      _ = _ := (LinearMap.congr_fun (N.parameterEvaluation_map hP χ₀ Z T) x).symm
  intro x
  exact DFunLike.congr_fun he x

/-- An evaluation-preserving compact isomorphism for a fixed inducing
coefficient restricts to a compact isomorphism for every split summand
of that coefficient. -/
theorem parameterEvaluation_retract_compactEquiv
    (χ₀ : PairCharacter N.parabolicData.parabolicPair) {W : PairModule.{u} L}
    (i : W ⟶ Z) (p : Z ⟶ W) (hip : i ≫ p = 𝟙 W)
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    let F₀ := N.parameterFunctor χ₀ hP
    let F := N.parameterFunctor χ hP
    let X₀ := F₀.obj Z
    let X := F.obj Z
    let W₀ := F₀.obj W
    let W' := F.obj W
    letI := X₀.coaction
    letI := X.coaction
    letI := W₀.coaction
    letI := W'.coaction
    ∀ (j : Hom ℂ A X₀.V X.V) (k : Hom ℂ A X.V X₀.V),
      Function.LeftInverse k j → Function.RightInverse k j →
      (∀ x, N.parameterEvaluation hP χ Z (j x) = N.parameterEvaluation hP χ₀ Z x) →
      ∃ e : Hom ℂ A W₀.V W'.V, Function.Bijective e ∧
        ∀ x, N.parameterEvaluation hP χ W (e x) = N.parameterEvaluation hP χ₀ W x := by
  intro F₀ F X₀ X W₀ W' j k hkj hjk he
  letI := X₀.coaction
  letI := X.coaction
  letI := W₀.coaction
  letI := W'.coaction
  let i₀ := PairModule.toComoduleHom (PairModule.morphism_intertwines (F₀.map i))
  let i₁ := PairModule.toComoduleHom (PairModule.morphism_intertwines (F.map i))
  let p₀ := PairModule.toComoduleHom (PairModule.morphism_intertwines (F₀.map p))
  let p₁ := PairModule.toComoduleHom (PairModule.morphism_intertwines (F.map p))
  have hret₀ (x : W₀.V) : p₀ (i₀ x) = x := by
    have h : F₀.map i ≫ F₀.map p = 𝟙 W₀ := by rw [← F₀.map_comp, hip, F₀.map_id]
    exact LinearMap.congr_fun (congrArg PairModule.linearMap h) x
  have hret₁ (x : W'.V) : p₁ (i₁ x) = x := by
    have h : F.map i ≫ F.map p = 𝟙 W' := by rw [← F.map_comp, hip, F.map_id]
    exact LinearMap.congr_fun (congrArg PairModule.linearMap h) x
  have hJ (x : X₀.V) : i₁ (p₁ (j x)) = j (i₀ (p₀ x)) := by
    have h := N.parameterEvaluation_inducedMap_compact_naturality hP χ Z χ₀ (p ≫ i)
      hspan j j he he x
    change PairModule.linearMap (F.map (p ≫ i)) (j x) =
      j (PairModule.linearMap (F₀.map (p ≫ i)) x) at h
    rw [F.map_comp, F₀.map_comp, PairModule.linearMap_comp, PairModule.linearMap_comp] at h
    exact h
  let a := p₁.comp (j.comp i₀)
  let b := p₀.comp (k.comp i₁)
  have hba : Function.LeftInverse b a := by
    intro x
    change p₀ (k (i₁ (p₁ (j (i₀ x))))) = x
    rw [hJ, hkj, hret₀, hret₀]
  have hab : Function.RightInverse b a := by
    intro x
    change p₁ (j (i₀ (p₀ (k (i₁ x))))) = x
    rw [← hJ, hjk, hret₁, hret₁]
  refine ⟨a, ⟨hba.injective, hab.surjective⟩, fun x ↦ ?_⟩
  change N.parameterEvaluation hP χ W (PairModule.linearMap (F.map p) (j (i₀ x))) = _
  calc
    _ = PairModule.linearMap p (N.parameterEvaluation hP χ Z (j (i₀ x))) :=
      LinearMap.congr_fun (N.parameterEvaluation_map hP χ Z p) _
    _ = PairModule.linearMap p (N.parameterEvaluation hP χ₀ Z (i₀ x)) :=
      congrArg (PairModule.linearMap p) (he (i₀ x))
    _ = PairModule.linearMap p (PairModule.linearMap i (N.parameterEvaluation hP χ₀ W x)) :=
      congrArg (PairModule.linearMap p) (LinearMap.congr_fun (N.parameterEvaluation_map hP χ₀ W i) x)
    _ = N.parameterEvaluation hP χ₀ W x := by
      rw [← LinearMap.comp_apply, ← PairModule.linearMap_comp, hip, PairModule.linearMap_id]
      rfl

/-- Injectivity of an intermediate intertwiner on the restricted compact
multiplicity implies injectivity of its induced map on the ambient
multiplicity. The maps use the algebraic ordinary modules and their
specified evaluations. -/
theorem parameterEvaluation_induced_multiplicity_injective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {Z' : PairModule.{u} L} (T : Z ⟶ Z')
    (F : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hF : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap F) =
      (PairModule.linearMap T).comp (N.parameterEvaluation hP χ Z))
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    letI := dV
    letI := (S).coaction
    letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
    letI := (Fibre).coaction
    (∀ f g : Hom ℂ B V (Fibre).V,
      (∀ v, PairModule.linearMap T (f v) = PairModule.linearMap T (g v)) → f = g) →
    ∀ f g : Hom ℂ A V (S).V,
      (∀ v, PairModule.linearMap F (f v) = PairModule.linearMap F (g v)) → f = g := by
  letI := dV
  letI := (S).coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
  letI := (Fibre).coaction
  intro hT f g hfg
  apply N.parameterEvaluationCompactHom_injective hP χ Z hspan dV
  apply hT
  intro v
  change PairModule.linearMap T (N.parameterEvaluation hP χ Z (f v)) =
    PairModule.linearMap T (N.parameterEvaluation hP χ Z (g v))
  have he (x : (S).V) := LinearMap.congr_fun hF x
  exact (he (f v)).symm.trans ((congrArg (N.parameterEvaluation hP χ Z') (hfg v)).trans (he (g v)))

/-- Injectivity on the restricted compact multiplicity passes to an
actual Knapp–Stein factor expressed by two inducing evaluations. -/
theorem parameterEvaluation_staged_multiplicity_injective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hχ : (χ.value : B) = 1)
    {X Y : PairModule.{u} P} {Z' : PairModule.{u} L}
    (e : X ≅ (N.parameterFunctor χ hP).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ hP).obj Z') (T : Z ⟶ Z') (F : X ⟶ Y)
    (hF : (N.parameterEvaluation hP χ Z').comp (PairModule.linearMap (F ≫ e'.hom)) =
      (PairModule.linearMap T).comp ((N.parameterEvaluation hP χ Z).comp (PairModule.linearMap e.hom)))
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    letI := dV
    letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
    letI := Z.coaction
    letI := X.coaction
    (∀ f g : Hom ℂ B V Z.V,
      (∀ v, PairModule.linearMap T (f v) = PairModule.linearMap T (g v)) → f = g) →
    ∀ f g : Hom ℂ A V X.V,
      (∀ v, PairModule.linearMap F (f v) = PairModule.linearMap F (g v)) → f = g := by
  letI := dV
  letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
  letI := Z.coaction
  letI := X.coaction
  intro hT f g hfg
  let C := (N.parameterFunctor χ hP).obj Z
  letI := C.coaction
  let E := PairModule.toComoduleHom (PairModule.morphism_intertwines e.hom)
  let E' := PairModule.toComoduleHom (PairModule.morphism_intertwines e.inv)
  have hA := N.parameterEvaluation_staged_factor hP χ Z e e' T F hF
  let induced := (N.parameterFunctor χ hP).map T
  have hEq : E.comp f = E.comp g := by
    let Inj (c : TauCeti.Comodule ℂ B Z.V) : Prop :=
      letI := c
      ∀ f g : Hom ℂ B V Z.V,
        (∀ v, PairModule.linearMap T (f v) = PairModule.linearMap T (g v)) → f = g
    have hFibre : Inj (Fibre).coaction :=
      (N.parameterFibre_coaction_eq χ Z hχ).symm ▸ (show Inj Z.coaction from hT)
    apply N.parameterEvaluation_induced_multiplicity_injective hP χ Z hspan T induced
      (N.parameterEvaluation_map hP χ Z T) dV hFibre
    intro v
    have hv := congrArg (PairModule.linearMap e'.hom) (hfg v)
    have hComp : F ≫ e'.hom = e.hom ≫ induced := by rw [hA]; simp [induced]
    change PairModule.linearMap (F ≫ e'.hom) (f v) =
      PairModule.linearMap (F ≫ e'.hom) (g v) at hv
    rw [hComp] at hv
    exact hv
  have hInv (x : X.V) : E' (E x) = x :=
    LinearMap.congr_fun (congrArg PairModule.linearMap e.hom_inv_id) x
  ext v
  exact (hInv (f v)).symm.trans ((congrArg E' (DFunLike.congr_fun hEq v)).trans (hInv (g v)))

open TauCeti.UniversalEnvelopingAlgebra

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

/-- If the compact and parabolic Lie algebras span the ambient algebra
and the compact inducing group has tangent algebra their intersection,
each compact inducing-coefficient map lifts to normalized ordinary induction. -/
theorem parameterEvaluationCompactHom_surjective_of_tangent_intersection
    (k : LieSubalgebra ℂ g) (Q : AlgebraicPair A k) (V : PairModule.{u} Q)
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hA : (k.incl.toLinearMap.rTensor A).comp Q.adjoint.coact = P.adjoint.coact.comp k.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (t : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A t) x = ⁅P.inclusion t, x⁆)
    (hspan : (D).toSubmodule ⊔ k.toSubmodule = ⊤)
    (hinter : ∀ x : (D), (x : g) ∈ k → x ∈ N.parabolicData.parabolicPair.inclusion.range) :
    Function.Surjective (N.parameterEvaluationCompactHom hP χ Z V.coaction) := by
  let _ := V.coaction
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B V.V := Corestrict (r₀)
  let _ := (Fibre).coaction
  intro φ
  let X := RationalInduction.pairModule k P Q V hP hA hinc hder
  let X₀ := PairModule.restrictCompact N.parabolicData.compact X
  let _ := X.coaction
  let _ : TauCeti.Comodule ℂ A X₀.V := X.coaction
  let _ : TauCeti.Comodule ℂ B X₀.V := X₀.coaction
  let j := compactLieInducedGenerator k V.action
  let J : Hom ℂ A V.V X.V := ⟨j, RationalInduction.generator_rational k V.action P.adjoint hP
    Q.adjoint V.coaction hA (RationalInduction.inducing_covariance k Q V)⟩
  let J₀ : Hom ℂ B V.V X₀.V := corestrictHom (r₀) J
  have hφ (x : k.comap (D).incl) (v : V.V) :
      φ (V.action (parabolicCompactIntersectionInclusion (D) k x) v) =
        (Fibre).action x.val (φ v) := by
    obtain ⟨t, ht⟩ := hinter x.val x.property
    let a := N.parabolicData.compact.tangent t
    have hi : Q.inclusion a = parabolicCompactIntersectionInclusion (D) k x := by
      apply Subtype.ext
      calc
        ((Q.inclusion a : k) : g) = P.inclusion a := DFunLike.congr_fun hinc a
        _ = (P₀).inclusion t := (DFunLike.congr_fun N.parabolicData.compact.inclusion_eq t).symm
        _ = (x.val : g) := (DFunLike.congr_fun N.parabolicData.parabolic_inclusion t).symm.trans
          (congrArg Subtype.val ht)
    rw [← hi]
    change φ (V.action (Q.inclusion a) v) = (Fibre).action x.val (φ v)
    rw [← ht]
    have hv := LinearMap.congr_fun (V.differential a) v
    have hw := LinearMap.congr_fun ((Fibre).differential t) (φ v)
    have htan : LinearMap.tensorComponent (tangentFunctional B t)
        (TensorProduct.map LinearMap.id (r) (V.coact v)) =
          LinearMap.tensorComponent (tangentFunctional A a) (V.coact v) := by
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply, N.parabolicData.compact.tangent_eq]
    exact (congrArg φ (hv.trans htan.symm)).trans
      ((RationalComodule.differential_natural t φ v).symm.trans hw.symm)
  obtain ⟨F, ⟨hgen, hF⟩, _⟩ := existsUnique_parabolicLift_of_sup_eq_top
    (D) k hspan V.action (Fibre).action φ.toLinearMap hφ
  have hLie (x : (D)) (w : X.V) : F (X.action x.val w) = (Fibre).action x (F w) := by
    have hh := hF (UniversalEnvelopingAlgebra.ι ℂ x) w
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at hh
    exact hh
  let Xp := PairModule.inflate (D).incl N.parabolicData.parabolic_inclusion
    N.parabolicData.parabolic_adjoint X₀
  have hcol : F.rTensor B ∘ₗ X₀.coact = (Fibre).coact ∘ₗ F :=
    colinear_of_lie_generators Xp (Fibre) (Corestrict (r₀)) j φ.toLinearMap
      J₀.map_coact φ.map_coact F hLie hgen
      (fun E hjE hstable ↦ compactLieInduced_parabolic_generates (D) k hspan V.action E hjE hstable)
  have hres : PairModule.IntertwinesRestriction (D).incl (r) X (Fibre) F := by
    refine ⟨hLie, ?_⟩
    apply LinearMap.ext
    intro w
    have hw := (LinearMap.congr_fun hcol w).symm
    change (Fibre).coact (F w) = F.rTensor B (TensorProduct.map LinearMap.id (r) (X.coact w)) at hw
    rwa [LinearMap.rTensor_map, LinearMap.comp_id] at hw
  obtain ⟨T, hT, hTe⟩ := N.parameterEvaluation_exists_lift hP χ Z X F hres
  let t : Hom ℂ A X.V (S).V := PairModule.toComoduleHom hT
  refine ⟨t.comp J, TauCeti.Comodule.Hom.ext fun v ↦ ?_⟩
  change N.parameterEvaluation hP χ Z (T (j v)) = φ v
  exact (LinearMap.congr_fun hTe (j v)).trans (hgen v)

/-- Frobenius reciprocity on the locus where complex algebraic points
separate the compact inducing coordinate algebra. -/
theorem parameterEvaluationCompactHom_surjective
    (k : LieSubalgebra ℂ g) (Q : AlgebraicPair A k) (V : PairModule.{u} Q)
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hA : (k.incl.toLinearMap.rTensor A).comp Q.adjoint.coact = P.adjoint.coact.comp k.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (t : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A t) x = ⁅P.inclusion t, x⁆)
    (_hB : AlgebraicPointsSeparate B)
    (hspan : (D).toSubmodule ⊔ k.toSubmodule = ⊤)
    (hinter : ∀ x : (D), (x : g) ∈ k → x ∈ N.parabolicData.parabolicPair.inclusion.range) :
    Function.Surjective (N.parameterEvaluationCompactHom hP χ Z V.coaction) :=
  N.parameterEvaluationCompactHom_surjective_of_tangent_intersection hP χ Z
    k Q V hinc hA hder hspan hinter

end ClassicalFPP.OrdinaryInduction.NormalizedData
