import ClassicalFPP.SectionFourCentralOrdinaryPositiveSupport
import ClassicalFPP.SectionFourSignComplementaryFibre

/-! Multiplicity of the prescribed ordinary inducing tensor in the exterior realization. -/

noncomputable section

open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s a b : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "B" => centralOrdinaryIsotropicBasis s hs
local notation "W" => (⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))
local notation "C" => corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n a b)
local notation "Idx" => Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b
local notation "w" => ((B).exteriorPower a).tensorProduct ((B).exteriorPower b)
local notation "axis" => fun q : Line ↦ (centralOrdinaryLineAxis s hs q).val

private local instance : AddCommGroup W := TensorProduct.addCommGroup

/-- The positive extremal coefficient can detect only the two columns
complementary to the negative plane axes and the trivial lines. -/
theorem centralOrdinaryExteriorInducing_positiveCoordinate_support
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))

    (ha : s + a = n) (F : W →ₗ[ℂ] Z.V) (hF : F.rTensor O ∘ₗ (C).coact = Z.coact ∘ₗ F)
    (Q : Idx) (hQ : (R.basis.coord (fun _ ↦ (true, 0))) (F ((w) Q)) ≠ 0) :
    let Pneg := Finset.univ.image (fun k ↦ centralOrdinaryIsotropicAxis hs k 1)
    let L₀ := Sᶜ.image (axis)
    Q.1.val = Pnegᶜ ∧ Q.2.val = (Pneg ∪ L₀)ᶜ := by
  classical
  intro Pneg L₀
  let e (k : Fin s) (t : Fin 2) := centralOrdinaryIsotropicAxis hs k t
  let p (k : Fin s) := centralOrdinaryPairedAxis s hs k
  let L : Finset (Fin n) := Finset.univ.image (axis)
  have he (k : Fin s) (t : Fin 2) : centralSplitAxis s hs (e k t) = p k :=
    (centralOrdinaryPlaneIndex s hs (p k) k.isLt t).prop
  have hr (k : Fin s) : (e k 1).rev = e k 0 := by
    change ((centralSplitAxisRepresentative s (p k)).rev).rev = centralSplitAxisRepresentative s (p k)
    exact Fin.rev_rev _
  have haxis (q₁ q₂ : Line) (h : (axis) q₁ = (axis) q₂) : q₁ = q₂ :=
    Subtype.ext (((centralOrdinaryLineAxis s hs q₁).prop.symm.trans
      (congrArg (centralSplitAxis s hs) h)).trans (centralOrdinaryLineAxis s hs q₂).prop)
  have hcover (i : Fin n) : i ∈ Pneg ∨ i ∈ Pneg.image Fin.rev ∨ i ∈ L := by
    let r := centralSplitAxis s hs i
    by_cases h : r.val < s
    · let k : Fin s := ⟨r.val, h⟩
      have hk : p k = r := Fin.ext rfl
      have hn : e k 1 ∈ Pneg := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      rcases (centralSplitAxis_eq_iff s hs r i).mp rfl with hi | ⟨_, hi⟩
      · right
        left
        refine Finset.mem_image.mpr ⟨e k 1, hn, ?_⟩
        rw [hr]
        change centralSplitAxisRepresentative s (p k) = i
        rw [hk, hi]
      · left
        change i ∈ Finset.univ.image (fun j ↦ e j 1)
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
        change (centralSplitAxisRepresentative s (p k)).rev = i
        rw [hk, hi]
    · right
      right
      let q : Line := ⟨r, Nat.le_of_not_gt h⟩
      refine Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩
      exact (congrArg Subtype.val (centralOrdinaryLineAxis_unique s hs q ⟨i, rfl⟩)).symm
  have hdis : Disjoint Pneg L := by
    apply Finset.disjoint_left.mpr
    intro i hi hL
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hL
    have hx := congrArg (centralSplitAxis s hs) hq
    change centralSplitAxis s hs ((axis) q) = centralSplitAxis s hs (e k 1) at hx
    rw [(centralOrdinaryLineAxis s hs q).prop, he] at hx
    exact (Nat.not_lt_of_ge q.prop) (hx.symm ▸ k.isLt)
  have hL₀ : L₀ ⊆ L := Finset.image_mono (axis) (Finset.subset_univ _)
  have hinj : Function.Injective (fun k ↦ e k 1) := by
    intro k j h
    have hx := congrArg (centralSplitAxis s hs) h
    change centralSplitAxis s hs (e k 1) = centralSplitAxis s hs (e j 1) at hx
    rw [he, he] at hx
    exact Fin.ext (congrArg (fun q : Fin (n - s) ↦ q.val) hx)
  have hcard : Pneg.card = s := by
    change (Finset.univ.image (fun k ↦ e k 1)).card = s
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdeg : Q.1.valᶜ.card = Pneg.card := by
    rw [hcard, Finset.card_compl, Fintype.card_fin, Q.1.prop]
    omega
  apply sign_primalExterior_monomials_unique Pneg L L₀ Q.1.val Q.2.val Fin.rev hcover hdis hL₀ hdeg
  · intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    change (if (e k 1).rev ∈ Q.1.val then (1 : ℤ) else 0) +
      (if (e k 1).rev ∈ Q.2.val then 1 else 0) -
      (if e k 1 ∈ Q.1.val then 1 else 0) - (if e k 1 ∈ Q.2.val then 1 else 0) = 2
    rw [hr]
    have h := centralOrdinaryExteriorInducing_positiveCoordinate_planeDegree hs S R F hF Q hQ k
    have hsum (U : Finset (Fin n)) :
        (∑ i ∈ U, centralOrdinaryPlaneDegree hs k i) =
          (if e k 0 ∈ U then (1 : ℤ) else 0) - (if e k 1 ∈ U then 1 else 0) := by
      simp only [e, centralOrdinaryPlaneDegree, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [hsum, hsum] at h
    linarith
  · intro i hi
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
    have hq : (axis) q ∈ L₀ ↔ q ∉ S := by
      constructor
      · rintro h
        obtain ⟨q', hq', h⟩ := Finset.mem_image.mp h
        exact Finset.mem_compl.mp (haxis q' q h ▸ hq')
      · intro h
        exact Finset.mem_image.mpr ⟨q, Finset.mem_compl.mpr h, rfl⟩
    have h := centralOrdinaryExteriorInducing_positiveCoordinate_lineParity hs S R F hF Q hQ q
    dsimp only at h
    by_cases hq' : q ∈ S
    · have hnot : (axis) q ∉ L₀ := fun hm ↦ (hq.mp hm) hq'
      simpa only [if_neg hnot, if_pos hq'] using h
    · have hm : (axis) q ∈ L₀ := hq.mpr hq'
      simpa only [if_pos hm, if_neg hq'] using h

/-- Evaluation of the positive extremal coefficient embeds the space of
compact maps to the inducing tensor into the ground field. -/
theorem centralOrdinaryExteriorInducing_exists_embedding
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (ha : s + a = n) :
    letI := (C)
    letI := Z.coaction
    ∃ E : Hom ℂ O W Z.V →ₗ[ℂ] ℂ, Function.Injective E := by
  classical
  let _ := (C)
  let _ := Z.coaction
  let H := Hom ℂ O W Z.V
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  have hzero (F : H) (h : ∀ Q : Idx, (R.basis.coord (fun _ ↦ (true, 0))) (F ((w) Q)) = 0) : F = 0 := by
    have hℓ : (R.basis.coord (fun _ ↦ (true, 0))).comp F.toLinearMap = 0 := (w).ext h
    have hF := centralOrdinaryExteriorInducing_zero_of_positiveCoordinate_zero hs S R
      F.toLinearMap F.map_coact hℓ
    exact Hom.ext (LinearMap.congr_fun hF)
  by_cases h : ∃ (F : H) (Q : Idx), (R.basis.coord (fun _ ↦ (true, 0))) (F ((w) Q)) ≠ 0
  · obtain ⟨F, Q, hQ⟩ := h
    have huniq (U : H) (T : Idx) (hT : (R.basis.coord (fun _ ↦ (true, 0))) (U ((w) T)) ≠ 0) : T = Q := by
      obtain ⟨hq₁, hq₂⟩ := centralOrdinaryExteriorInducing_positiveCoordinate_support hs S R
        ha F.toLinearMap F.map_coact Q hQ
      obtain ⟨ht₁, ht₂⟩ := centralOrdinaryExteriorInducing_positiveCoordinate_support hs S R
        ha U.toLinearMap U.map_coact T hT
      exact Prod.ext (Subtype.ext (ht₁.trans hq₁.symm)) (Subtype.ext (ht₂.trans hq₂.symm))
    let E : H →ₗ[ℂ] ℂ :=
      { toFun := fun F ↦ (R.basis.coord (fun _ ↦ (true, 0))) (F ((w) Q))
        map_add' := fun F G ↦ map_add (R.basis.coord (fun _ ↦ (true, 0))) (F ((w) Q)) (G ((w) Q))
        map_smul' := fun t F ↦ map_smul (R.basis.coord (fun _ ↦ (true, 0))) t (F ((w) Q)) }
    have hker : LinearMap.ker E = ⊥ := by
      apply le_antisymm _ bot_le
      intro U hU
      apply (Submodule.mem_bot ℂ).mpr
      apply hzero U
      intro T
      by_contra hn
      have hT := huniq U T hn
      subst T
      exact hn (LinearMap.mem_ker.mp hU)
    exact ⟨E, (LinearMap.ker_eq_bot (f := E)).mp hker⟩
  · have hz (F : H) : F = 0 := hzero F fun Q ↦ by
      by_contra hn
      exact h ⟨F, Q, hn⟩
    exact ⟨0, fun F G _ ↦ (hz F).trans (hz G).symm⟩

/-- On the determinant-twisted exterior tensor of the prescribed column
lengths, the multiplicity of the discrete-plane and line tensor is at most one. -/
theorem centralOrdinaryExteriorInducing_finrank_le_one
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (ha : s + a = n) :
    letI := (C)
    letI := Z.coaction
    Module.finrank ℂ (Hom ℂ O W Z.V) ≤ 1 := by
  obtain ⟨E, hE⟩ := centralOrdinaryExteriorInducing_exists_embedding hs S R ha
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective (f := E) hE

end ClassicalFPP.SectionFour
