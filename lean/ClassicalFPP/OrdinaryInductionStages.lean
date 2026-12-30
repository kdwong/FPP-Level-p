import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! Algebraic ordinary induction through an intermediate Levi. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B C g h l : Type u}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (O : NormalizedData P Q) (M : NormalizedData Q L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (χ : PairCharacter O.parabolicData.parabolicPair)
  (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "T" => (M.parameterFunctor ξ hQ).obj Z
local notation "S" => (O.parameterFunctor χ hP).obj (T)
local notation "e₁" => M.parameterEvaluation hQ ξ Z
local notation "e₂" => O.parameterEvaluation hP χ (T)
local notation "pO" => O.parabolicData.parabolic
local notation "pM" => M.parabolicData.parabolic

/-- The composite inducing evaluation separates compact translates
in successive ordinary inductions. -/
theorem stagedEvaluation_separating_compact_translates
    (hχ : (χ.value : C) = 1) (hA : AlgebraicPointsSeparate A) (hC : AlgebraicPointsSeparate C)
    (hO : (pO).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤)
    (x : (S).V) (hx : ∀ k : WithConv (A →ₐ[ℂ] ℂ),
      (e₁) ((e₂) (atPoint k.ofConv (S).coaction x)) = 0) : x = 0 := by
  let idA : WithConv (A →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ) := MonoidHom.id _
  let idC : WithConv (C →ₐ[ℂ] ℂ) →* WithConv (C →ₐ[ℂ] ℂ) := MonoidHom.id _
  have hA' : SeparatingPointFamily (fun k ↦ (idA k).ofConv) :=
    fun a b e ↦ hA a b (fun k ↦ e (toConv k))
  have hC' : SeparatingPointFamily (fun k ↦ (idC k).ofConv) :=
    fun a b e ↦ hC a b (fun k ↦ e (toConv k))
  apply O.parameterEvaluation_separating_compact_translates hP (T) hO idA hA' χ
  intro k
  apply M.parameterEvaluation_separating_compact_translates hQ Z hM idC hC' ξ
  intro q
  let q' := toConv (q.ofConv.comp O.parabolicData.compact.coordinate.toAlgHom)
  change (e₁) (atPoint q.ofConv (T).coaction ((e₂) (atPoint k.ofConv (S).coaction x))) = 0
  rw [O.parameterEvaluation_atPoint hP χ (T) hχ, ← atPoint_convMul (S).coaction q' k]
  exact hx (q' * k)

section Comparison

variable (N : NormalizedData P L) (ν : PairCharacter N.parabolicData.parabolicPair)

local notation "pN" => N.parabolicData.parabolic
local notation "S₀" => (N.parameterFunctor ν hP).obj Z
local notation "e₀" => N.parameterEvaluation hP ν Z
local notation "rO" => O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rM" => M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rN" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation:arg "dO" x:arg => O.halfDensity.differential x + χ.differential x
local notation:arg "dM" x:arg => M.halfDensity.differential x + ξ.differential x
local notation:arg "dN" x:arg => N.halfDensity.differential x + ν.differential x

/-- In the fixed intermediate coefficient, a map of compact modules is
determined by its evaluation in the original coefficient. In particular,
a compact identification that preserves composite evaluation preserves
the outer evaluation itself. -/
theorem innerEvaluation_cancel_compact
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (cV : TauCeti.Comodule ℂ C V) :
    letI := cV
    letI := (T).coaction
    ∀ f g : Hom ℂ C V (T).V, (∀ v, (e₁) (f v) = (e₁) (g v)) → f = g := by
  letI := cV
  letI := (T).coaction
  intro f g h
  let F := f + (-1 : ℂ) • g
  have hF (v : V) : (e₁) (F v) = 0 := by
    change (e₁) (f v + (-1 : ℂ) • g v) = 0
    rw [map_add, map_smul, h, neg_one_smul, add_neg_cancel]
  have hzero := M.parameterEvaluation_compactMap_eq_zero hQ ξ Z hM F hF
  apply TauCeti.Comodule.Hom.ext
  intro v
  have hv := LinearMap.congr_fun hzero v
  change f v + (-1 : ℂ) • g v = 0 at hv
  rw [neg_one_smul, ← sub_eq_add_neg] at hv
  exact sub_eq_zero.mp hv

/-- A compact map between two outer inductions of the same intermediate
coefficient preserves its evaluation if it preserves the composite
evaluation in the original coefficient. -/
theorem outerEvaluation_eq_of_composite
    (χ₀ : PairCharacter O.parabolicData.parabolicPair)
    (hχ₀ : (χ₀.value : C) = 1) (hχ : (χ.value : C) = 1)
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤) :
    let X := (O.parameterFunctor χ₀ hP).obj (T)
    letI := X.coaction
    letI := (S).coaction
    ∀ j : Hom ℂ A X.V (S).V,
      (∀ x, (e₁) ((e₂) (j x)) = (e₁) (O.parameterEvaluation hP χ₀ (T) x)) →
      ∀ x, (e₂) (j x) = O.parameterEvaluation hP χ₀ (T) x := by
  intro X j hj
  letI := X.coaction
  letI := (S).coaction
  let r := O.parabolicData.compact.coordinate.toCoalgHom
  let d : TauCeti.Comodule ℂ C X.V := Corestrict r
  letI := d
  letI := (T).coaction
  let F := O.parameterEvaluationFixedFibre hP χ (T) X.coaction hχ j
  let G := O.parameterEvaluationFixedFibre hP χ₀ (T) X.coaction hχ₀ (Hom.id ℂ A X.V)
  have hF (x : X.V) : F x = (e₂) (j x) :=
    O.parameterEvaluationFixedFibre_apply hP χ (T) X.coaction hχ j x
  have hG (x : X.V) : G x = O.parameterEvaluation hP χ₀ (T) x :=
    O.parameterEvaluationFixedFibre_apply hP χ₀ (T) X.coaction hχ₀ (Hom.id ℂ A X.V) x
  have hFG : F = G :=
    innerEvaluation_cancel_compact M hQ ξ Z hM d F G (fun x ↦ by rw [hF, hG, hj])
  intro x
  exact (hF x).symm.trans ((DFunLike.congr_fun hFG x).trans (hG x))

/-- Transport through a stages isomorphism converts preservation of
the original inducing evaluation into preservation of the outer one. -/
theorem outerEvaluation_transport_eq
    (χ₀ : PairCharacter O.parabolicData.parabolicPair)
    (hχ₀ : (χ₀.value : C) = 1) (hχ : (χ.value : C) = 1)
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤)
    {X₀ X : Representations.{u} P}
    (E₀ : X₀ ≅ (O.parameterFunctor χ₀ hP).obj (T)) (E : X ≅ S)
    (d₀ : X₀.V →ₗ[ℂ] Z.V) (d : X.V →ₗ[ℂ] Z.V)
    (he₀ : (e₁).comp ((O.parameterEvaluation hP χ₀ (T)).comp (Representations.linearMap E₀.hom)) = d₀)
    (he : (e₁).comp ((e₂).comp (Representations.linearMap E.hom)) = d) :
    letI := X₀.coaction
    letI := X.coaction
    ∀ j : Hom ℂ A X₀.V X.V, (∀ x, d (j x) = d₀ x) →
      ∀ x, (e₂) (Representations.linearMap E.hom (j x)) =
        O.parameterEvaluation hP χ₀ (T) (Representations.linearMap E₀.hom x) := by
  intro j hj x
  letI := X₀.coaction
  letI := X.coaction
  let S₁ := (O.parameterFunctor χ₀ hP).obj (T)
  letI := S₁.coaction
  letI := (S).coaction
  let i : Hom ℂ A S₁.V X₀.V := Representations.toComoduleHom (Representations.morphism_intertwines E₀.inv)
  let o : Hom ℂ A X.V (S).V := Representations.toComoduleHom (Representations.morphism_intertwines E.hom)
  let J : Hom ℂ A S₁.V (S).V := o.comp (j.comp i)
  have hi (u : ((O.parameterFunctor χ₀ hP).obj (T)).V) :
      Representations.linearMap E₀.hom (i u) = u :=
    LinearMap.congr_fun (congrArg Representations.linearMap E₀.inv_hom_id) u
  have hJ := O.outerEvaluation_eq_of_composite M hP hQ χ ξ Z χ₀ hχ₀ hχ hM J (fun u ↦ by
    change (e₁) ((e₂) (Representations.linearMap E.hom (j (i u)))) = _
    calc
      _ = d (j (i u)) := LinearMap.congr_fun he _
      _ = d₀ (i u) := hj _
      _ = (e₁) (O.parameterEvaluation hP χ₀ (T) (Representations.linearMap E₀.hom (i u))) :=
        (LinearMap.congr_fun he₀ _).symm
      _ = _ := by rw [hi])
  have h := hJ (Representations.linearMap E₀.hom x)
  change (e₂) (Representations.linearMap E.hom (j (Representations.linearMap E₀.inv (Representations.linearMap E₀.hom x)))) = _ at h
  have hx : Representations.linearMap E₀.inv (Representations.linearMap E₀.hom x) = x :=
    LinearMap.congr_fun (congrArg Representations.linearMap E₀.hom_inv_id) x
  rwa [hx] at h

set_option maxHeartbeats 2200000 in
/-- Normalized algebraic ordinary induction in stages for nested
parabolics with compatible compact restrictions and Levi projections.
The normalization hypothesis is the addition of the inner and outer
inducing differentials. Evaluation is the composite of the two counits. -/
theorem exists_stagesIso_preserving_evaluation
    (sectionO : h →ₗ⁅ℂ⁆ pO)
    (hsection : O.parabolicData.projection.comp sectionO = LieHom.id)
    (hj : ((pO).incl.comp sectionO).comp Q.inclusion = O.parabolicData.ambientPair.inclusion)
    (hja : (((pO).incl.comp sectionO).toLinearMap.rTensor C).comp Q.adjoint.coact =
      O.parabolicData.ambientPair.adjoint.coact.comp ((pO).incl.comp sectionO).toLinearMap)
    (a : pN →ₗ⁅ℂ⁆ pO) (b : pN →ₗ⁅ℂ⁆ pM) (c : pM →ₗ⁅ℂ⁆ pN)
    (ha : (pO).incl.comp a = (pN).incl)
    (hb : (pM).incl.comp b = O.parabolicData.projection.comp a)
    (hc : a.comp c = sectionO.comp (pM).incl)
    (hproj : N.parabolicData.projection = M.parabolicData.projection.comp b)
    (hNil : ∀ u : pO, O.parabolicData.projection u = 0 → ∃ w : pN, a w = u)
    (hr : (rM).comp (rO) = rN)
    (hd : ∀ w : pN, dN w = dO (a w) + dM (b w))
    (hdNil : ∀ u : pO, O.parabolicData.projection u = 0 → dO u = 0)
    (ψ : PairCharacter Q) (hψ : (ψ.value : C) = 1)
    (hψd : ∀ X : h, ψ.differential X = -dO (sectionO X))
    (hν : (ν.value : B) = 1) (hξ : (ξ.value : B) = 1) (hχ : (χ.value : C) = 1)
    (hO : (pO).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤) :
    ∃ E : S₀ ≅ S, ((e₁).comp (e₂)).comp (Representations.linearMap E.hom) = e₀ := by
  let j := (pO).incl.comp sectionO
  let r := O.parabolicData.compact
  let V := Representations.restrictCompact r S₀
  let V₁ := (Representations.restrictLieFunctor j hj hja).obj V
  have hbc (w : pM) : b (c w) = w := by
    apply Subtype.ext
    have h := DFunLike.congr_fun hb (c w)
    change (b (c w)).val = O.parabolicData.projection (a (c w)) at h
    rw [show a (c w) = sectionO w.val from DFunLike.congr_fun hc w] at h
    exact h.trans (DFunLike.congr_fun hsection w.val)
  have hinc : (pN).incl.comp c = j.comp (pM).incl := by
    apply LieHom.ext
    intro w
    change (pN).incl (c w) = (pO).incl (sectionO ((pM).incl w))
    exact (DFunLike.congr_fun ha (c w)).symm.trans
      (congrArg (fun z : pO ↦ (pO).incl z) (DFunLike.congr_fun hc w))
  have hproj' : N.parabolicData.projection.comp c = M.parabolicData.projection := by
    ext w
    change N.parabolicData.projection (c w) = _
    exact (DFunLike.congr_fun hproj (c w)).trans (congrArg M.parabolicData.projection (hbc w))
  have hdiff (w : pM) : dM w = dN (c w) + ψ.differential w.val := by
    rw [hd, hbc, show a (c w) = sectionO w.val from DFunLike.congr_fun hc w, hψd]
    abel
  obtain ⟨F, ⟨hF, hFe⟩, _⟩ := N.existsUnique_parameterEvaluation_restriction M hP hQ ν ξ Z
    r j hj hja c hinc hproj' hr ψ hψ hν hξ hdiff
  have hfcoV : (T).coact.comp F = (TensorProduct.map F LinearMap.id).comp V.coact := by
    have hc : (pairCharacterTwist ψ V₁).coact = V.coact :=
      (Representations.trivial_twist_restriction_coact r j hj hja ψ hψ (S₀)).trans
        (Representations.restrictCompact_coact r (S₀)).symm
    exact hF.2.trans (congrArg (fun d ↦ (TensorProduct.map F LinearMap.id).comp d) hc)
  have hfco : (T).coact.comp F = (TensorProduct.map F (rO)).comp (S₀).coact := by
    have ht : V.coact = (TensorProduct.map LinearMap.id (rO)).comp (S₀).coact :=
      Representations.restrictCompact_coact r (S₀)
    refine hfcoV.trans ((congrArg (fun d ↦ (TensorProduct.map F LinearMap.id).comp d) ht).trans
      (LinearMap.ext fun x ↦ ?_))
    change TensorProduct.map F LinearMap.id (TensorProduct.map LinearMap.id (rO) ((S₀).coact x)) =
      TensorProduct.map F (rO) ((S₀).coact x)
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  have hfNil (u : pO) (hu : O.parabolicData.projection u = 0) (x : (S₀).V) :
      F ((S₀).action u.val x) = 0 := by
    let D := O.parabolicData
    let R := D.radical
    letI := (V).coaction
    letI := (R).coaction
    letI := (T).coaction
    letI := D.ambientPair.adjoint
    letI := tensor ℂ C g (V).V
    letI := tensor ℂ C (R).V (V).V
    let i : Hom ℂ C (R).V g := ⟨D.radicalEmbedding, D.radical_adjoint⟩
    let f : Hom ℂ C (V).V (T).V := ⟨F, hfcoV.symm⟩
    obtain ⟨m, hm⟩ := (V).covariance
    have hmApply (y : R.V) (v : V.V) :
        m (D.radicalEmbedding y ⊗ₜ[ℂ] v) = (S₀).action (D.radicalEmbedding y) v := by
      change m.toLinearMap (D.radicalEmbedding y ⊗ₜ[ℂ] v) = _
      rw [hm]
      rfl
    let h := f.comp (m.comp (Hom.tensorMap i (Hom.id ℂ C (V).V)))
    have hzero : h.toLinearMap = 0 := by
      apply M.parameterEvaluation_compactMap_eq_zero hQ ξ Z hM h
      have he : (e₁).comp h.toLinearMap = 0 := by
        apply TensorProduct.ext'
        intro y v
        have hy : D.radicalEmbedding y ∈ LinearMap.range D.radicalEmbedding := ⟨y, rfl⟩
        rw [D.radical_range] at hy
        obtain ⟨u', hu', hu'y⟩ := Submodule.mem_map.mp hy
        obtain ⟨w, hw⟩ := hNil u' hu'
        have hb₀ : b w = 0 := by
          apply Subtype.ext
          refine (DFunLike.congr_fun hb w).trans ?_
          change O.parabolicData.projection (a w) = 0
          rw [hw]
          exact hu'
        have hp₀ : N.parabolicData.projection w = 0 := by
          rw [hproj, LieHom.comp_apply, hb₀, map_zero]
        have hdM₀ : dM (0 : pM) = 0 := by simp
        have hd₀ : dN w = 0 := by
          rw [hd, hb₀, hdM₀, add_zero, hw, hdNil _ hu']
        have hw' : w.val = D.radicalEmbedding y :=
          (DFunLike.congr_fun ha w).symm.trans ((congrArg Subtype.val hw).trans hu'y)
        change e₁ (F (m (D.radicalEmbedding y ⊗ₜ[ℂ] v))) = 0
        rw [hmApply, ← hw']
        have he := LinearMap.congr_fun hFe ((S₀).action w.val v)
        change (e₁) (F ((S₀).action w.val v)) = (e₀) ((S₀).action w.val v) at he
        refine he.trans ((N.parameterEvaluation_action hP ν Z w v).trans ?_)
        rw [hp₀, map_zero, LinearMap.zero_apply, hd₀, zero_smul, add_zero]
      exact fun t ↦ LinearMap.congr_fun he t
    have hu' : u.val ∈ LinearMap.range D.radicalEmbedding := by
      rw [D.radical_range]
      exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨y, hy⟩ := hu'
    have he := LinearMap.congr_fun hzero (y ⊗ₜ[ℂ] x)
    change F (m (D.radicalEmbedding y ⊗ₜ[ℂ] x)) = 0 at he
    calc
      F ((S₀).action u.val x) = F ((S₀).action (D.radicalEmbedding y) x) :=
        congrArg (fun z : g ↦ F ((S₀).action z x)) hy.symm
      _ = F (m (D.radicalEmbedding y ⊗ₜ[ℂ] x)) :=
        congrArg (fun z : (S₀).V ↦ F z) (hmApply y x).symm
      _ = 0 := he
  have hOuter : Representations.IntertwinesRestriction (pO).incl (rO) S₀
      (pairCharacterTwist χ (O.inflationFunctor.obj (T))) F := by
    refine ⟨?_, ?_⟩
    · intro u x
      let Y := O.parabolicData.projection u
      let w := u - sectionO Y
      have hw : O.parabolicData.projection w = 0 := by
        change O.parabolicData.projection (u - sectionO Y) = _
        rw [map_sub, show O.parabolicData.projection (sectionO Y) = Y from DFunLike.congr_fun hsection Y,
          sub_self]
      have he : u = sectionO Y + w := by dsimp [w]; abel
      let e : (S₀).V →ₗ[ℂ] (T).V := F
      have ht := congrArg (fun v : (S₀).V ↦ e v) (pairCharacterTwist_action ψ V₁ Y x)
      have hLie : e ((S₀).action (sectionO Y).val x + ψ.differential Y • x) =
          (T).action Y (e x) :=
        ht.symm.trans (hF.1 Y x)
      refine Eq.trans ?_ (O.parameterFibre_action χ (T) u (F x)).symm
      change F ((S₀).action u.val x) = (T).action Y (F x) + dO u • F x
      have hdo : dO u = dO (sectionO Y) := by
        calc
          dO u = dO (sectionO Y) + dO w := by rw [he, map_add, map_add]; abel
          _ = dO (sectionO Y) := by rw [hdNil w hw, add_zero]
      have hu : u.val = (sectionO Y).val + w.val :=
        congrArg (fun t : pO ↦ t.val) he
      have hact : (S₀).action u.val x =
          (S₀).action (sectionO Y).val x + (S₀).action w.val x := by
        rw [hu, map_add, LinearMap.add_apply]
      have hNil : e ((S₀).action w.val x) = 0 := hfNil w hw x
      have hSection : e ((S₀).action (sectionO Y).val x) - dO (sectionO Y) • e x =
          (T).action Y (e x) := by
        calc
          _ = e ((S₀).action (sectionO Y).val x + ψ.differential Y • x) := by
            rw [map_add, map_smul, hψd, neg_smul, sub_eq_add_neg]
          _ = _ := hLie
      change e ((S₀).action u.val x) = (T).action Y (e x) + dO u • e x
      rw [hact, map_add, hNil, add_zero, hdo]
      exact eq_add_of_sub_eq hSection
    · have hc := congrArg (fun d : TauCeti.Comodule ℂ C (T).V ↦ d.coact)
        (O.parameterFibre_coaction_eq χ (T) hχ)
      exact (congrArg (fun m ↦ m.comp F) hc).trans hfco
  obtain ⟨f₀, ⟨hf, hfe⟩, _⟩ := O.parameterEvaluation_existsUnique_lift hP χ (T) S₀ F hOuter
  let f : (S₀).V →ₗ[ℂ] (S).V := f₀
  let ev := (e₁).comp (e₂)
  have hfe' : ev.comp f = e₀ :=
    LinearMap.ext fun x ↦
      (congrArg (fun z : (T).V ↦ (e₁) z) (LinearMap.congr_fun hfe x)).trans
        (LinearMap.congr_fun hFe x)
  have hDirect : Representations.IntertwinesRestriction (pN).incl (rN) S
      (pairCharacterTwist ν (N.inflationFunctor.obj Z)) ev := by
    refine ⟨?_, ?_⟩
    · intro w x
      refine Eq.trans ?_ (N.parameterFibre_action ν Z w (ev x)).symm
      change e₁ (e₂ ((S).action w.val x)) =
        Z.action (N.parabolicData.projection w) ((e₁) ((e₂) x)) + dN w • (e₁) ((e₂) x)
      rw [← show (a w).val = w.val from DFunLike.congr_fun ha w,
        O.parameterEvaluation_action, map_add, map_smul,
        ← show (b w).val = O.parabolicData.projection (a w) from DFunLike.congr_fun hb w,
        M.parameterEvaluation_action, hd, add_smul]
      have hp : N.parabolicData.projection w = M.parabolicData.projection (b w) := DFunLike.congr_fun hproj w
      rw [hp]
      simp only [add_smul]
      abel
    · have h₁ := (M.parameterEvaluation_intertwinesRestriction hQ ξ Z).2
      have h₂ := (O.parameterEvaluation_intertwinesRestriction hP χ (T)).2
      have hN := congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ d.coact) (N.parameterFibre_coaction_eq ν Z hν)
      have hM' := congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ d.coact) (M.parameterFibre_coaction_eq ξ Z hξ)
      have hO' := congrArg (fun d : TauCeti.Comodule ℂ C (T).V ↦ d.coact) (O.parameterFibre_coaction_eq χ (T) hχ)
      have h₁' := (congrArg (fun m ↦ m.comp (e₁)) hM').symm.trans h₁
      have h₂' := (congrArg (fun m ↦ m.comp (e₂)) hO').symm.trans h₂
      refine (congrArg (fun m ↦ m.comp ev) hN).trans (LinearMap.ext fun x ↦ ?_)
      change Z.coact ((e₁) ((e₂) x)) =
        TensorProduct.map ev (rN) ((S).coact x)
      calc
        _ = TensorProduct.map (e₁) (rM) ((T).coact ((e₂) x)) :=
          LinearMap.congr_fun h₁' ((e₂) x)
        _ = TensorProduct.map (e₁) (rM) (TensorProduct.map (e₂) (rO) ((S).coact x)) :=
          congrArg (TensorProduct.map (e₁) (rM)) (LinearMap.congr_fun h₂' x)
        _ = _ := by rw [TensorProduct.map_map, hr]
  obtain ⟨f₀', ⟨hf', hfe'₂⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP ν Z S ev hDirect
  let f' : (S).V →ₗ[ℂ] (S₀).V := f₀'
  have h₀ : f'.comp f = LinearMap.id := by
    obtain ⟨_, _, unique⟩ := N.parameterEvaluation_existsUnique_lift hP ν Z S₀ e₀
      (N.parameterEvaluation_intertwinesRestriction hP ν Z)
    refine (unique _ ⟨Representations.intertwines_comp hf' hf, ?_⟩).trans
      (unique _ ⟨Representations.intertwines_id S₀, LinearMap.comp_id _⟩).symm
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hfe'₂ (f x)).trans (LinearMap.congr_fun hfe' x)
  have h₁ : f.comp f' = LinearMap.id := by
    have hEval : ev.comp (f.comp f') = ev :=
      LinearMap.ext fun x ↦ (LinearMap.congr_fun hfe' (f' x)).trans (LinearMap.congr_fun hfe'₂ x)
    letI := (S).coaction
    let j : Hom ℂ A (S).V (S).V :=
      Representations.toComoduleHom (Representations.intertwines_comp hf hf')
    have hj := O.outerEvaluation_eq_of_composite M hP hQ χ ξ Z χ hχ hχ hM j
      (fun x ↦ LinearMap.congr_fun hEval x)
    let d := j + (-1 : ℂ) • Hom.id ℂ A (S).V
    have hD := O.parameterEvaluation_compactMap_eq_zero hP χ (T) hO d (fun x ↦ by
      change (e₂) (j x + (-1 : ℂ) • x) = 0
      rw [map_add, map_smul, hj x, neg_one_smul, add_neg_cancel])
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hD x
    change (f.comp f') x + (-1 : ℂ) • x = 0 at hx
    rw [neg_one_smul, ← sub_eq_add_neg] at hx
    exact sub_eq_zero.mp hx
  let E : (S₀).V ≃ₗ[ℂ] (S).V :=
    LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids) f f' h₁ h₀
  refine ⟨Representations.isoOfLinearEquiv E hf, ?_⟩
  change ev.comp f = e₀
  exact hfe'

end Comparison

end ClassicalFPP.OrdinaryInduction.NormalizedData
