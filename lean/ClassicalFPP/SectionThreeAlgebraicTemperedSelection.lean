import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.PrescribedMultiplicityOneQuotients
import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.RationalFirstLevelTransport
import ClassicalFPP.SectionThreePrescribedLongImage
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Algebraic selection of the tempered summand and identification of the
prescribed quotient at the initial parameter. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- Compact multiplicity is preserved by an isomorphism of the actual
algebraic joint modules. -/
theorem compactMultiplicity_finrank_eq_of_iso (δ : CompactType A₀)
    {X Y : Representations.{u} P} (e : X ≅ Y) :
    letI := δ.action
    letI := X.coaction
    letI := Y.coaction
    Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) =
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) Y.V) := by
  letI := δ.action
  letI := X.coaction
  letI := Y.coaction
  let a : Hom ℂ A (Fin δ.dim → ℂ) X.V →ₗ[ℂ] Hom ℂ A (Fin δ.dim → ℂ) Y.V :=
    RationalComodule.postcompose (toComoduleHom (morphism_intertwines e.hom))
  let b : Hom ℂ A (Fin δ.dim → ℂ) Y.V →ₗ[ℂ] Hom ℂ A (Fin δ.dim → ℂ) X.V :=
    RationalComodule.postcompose (toComoduleHom (morphism_intertwines e.inv))
  have ha : a.comp b = LinearMap.id := by
    ext f x
    exact LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) (f x)
  have hb : b.comp a = LinearMap.id := by
    ext f x
    exact LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) (f x)
  exact (LinearEquiv.ofLinearMap a b ha hb).finrank_eq

/-- The simple prescribed quotient factors through the unique summand
retaining the lowest compact type. The factorization commutes with the
given quotient map. -/
theorem prescribedQuotient_selects_summand
    {I : Type*} [Fintype I] {S : I → Representations.{u} P} (b : Bicone S) (hb : b.IsBilimit)
    {J : Representations.{u} P} (q : b.pt ⟶ J) (hq : Function.Surjective (linearMap q))
    (hJ : J.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (δ : CompactType A₀) (hδ : δ.Occurs J.coaction)
    (hm : letI := δ.action; letI := b.pt.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) b.pt.V) = 1) :
    ∃ i : I, δ.Occurs (S i).coaction ∧
      (∀ j, δ.Occurs (S j).coaction → j = i) ∧
      Function.Surjective (linearMap (b.ι i ≫ q)) ∧ b.π i ≫ (b.ι i ≫ q) = q := by
  classical
  have hq0 : q ≠ 0 := by
    intro hz
    let _ := hJ.1
    obtain ⟨y, hy⟩ := exists_ne (0 : J.V)
    obtain ⟨x, hx⟩ := hq y
    exact hy (by simpa only [hz, linearMap_zero, LinearMap.zero_apply] using hx.symm)
  have hsum : q = ∑ i : I, b.π i ≫ (b.ι i ≫ q) := by
    calc
      q = (𝟙 b.pt) ≫ q := (Category.id_comp q).symm
      _ = _ := by rw [← IsBilimit.total hb, Preadditive.sum_comp]; simp only [Category.assoc]
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ q ≠ 0 := by
    by_contra! h
    apply hq0
    simpa only [h, comp_zero, Finset.sum_const_zero] using hsum
  let qᵢ := b.ι i ≫ q
  have hqᵢ := surjective_of_nonzero_of_irreducible qᵢ hJ hi
  let _ := δ.action
  let _ := J.coaction
  let _ := (S i).coaction
  let _ := b.pt.coaction
  let _ : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) b.pt.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨f, hf⟩ := hδ
  obtain ⟨a, ha⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines qᵢ)) hqᵢ f
  obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hat : a t ≠ 0 := by
    intro hz
    have h := DFunLike.congr_fun ha t
    change linearMap qᵢ (a t) = f t at h
    exact ht (by simpa only [hz, map_zero] using h.symm)
  have hI (x : (S i).V) : linearMap (b.π i) (linearMap (b.ι i) x) = x := by
    have h : b.ι i ≫ b.π i = 𝟙 (S i) := by simp
    exact LinearMap.congr_fun (congrArg linearMap h) x
  let a₀ := (toComoduleHom (morphism_intertwines (b.ι i))).comp a
  have ha₀ : a₀ ≠ 0 := by
    intro hz
    apply hat
    have h := hI (a t)
    change linearMap (b.π i) (a₀ t) = a t at h
    simpa only [hz, Hom.zero_apply, map_zero] using h.symm
  have huniq (j : I) (hj : δ.Occurs (S j).coaction) : j = i := by
    by_contra hji
    let _ := (S j).coaction
    obtain ⟨c, hc⟩ := hj
    let c₀ := (toComoduleHom (morphism_intertwines (b.ι j))).comp c
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' a₀ ha₀).mp hm c₀
    have hji₀ : b.ι j ≫ b.π i = 0 := by simp [Bicone.ι_π, hji]
    have hz₀ : z = 0 := by
      have h := congrArg (linearMap (b.π i)) (DFunLike.congr_fun hz t)
      change linearMap (b.π i) (z • linearMap (b.ι i) (a t)) =
        linearMap (b.ι j ≫ b.π i) (c t) at h
      rw [map_smul, hI, hji₀, linearMap_zero, LinearMap.zero_apply] at h
      exact (smul_eq_zero.mp h).resolve_right hat
    have hc₀ : c₀ = 0 := by rw [← hz, hz₀, zero_smul]
    apply hc
    apply LinearMap.ext
    intro u
    have hjj : b.ι j ≫ b.π j = 𝟙 (S j) := by simp
    have h := congrArg (linearMap (b.π j)) (DFunLike.congr_fun hc₀ u)
    simp only [Hom.zero_apply, map_zero] at h
    change linearMap (b.ι j ≫ b.π j) (c u) = 0 at h
    change c u = 0
    simpa only [hjj, linearMap_id, LinearMap.id_apply] using h
  refine ⟨i, ⟨a, fun hz ↦ hat (LinearMap.congr_fun hz t)⟩, huniq, hqᵢ, ?_⟩
  have hkill (j : I) (hji : j ≠ i) : b.ι j ≫ q = 0 := by
    by_contra hj
    let _ := (S j).coaction
    obtain ⟨c, hc⟩ := RationalComodule.postcompose_surjective hred
      (toComoduleHom (morphism_intertwines (b.ι j ≫ q)))
      (surjective_of_nonzero_of_irreducible _ hJ hj) f
    apply hji (huniq j ⟨c, ?_⟩)
    intro hz
    have h := DFunLike.congr_fun hc t
    change linearMap (b.ι j ≫ q) (c t) = f t at h
    have ht' : c t = 0 := LinearMap.congr_fun hz t
    exact ht (by simpa only [ht', map_zero] using h.symm)
  calc
    _ = ∑ j : I, b.π j ≫ (b.ι j ≫ q) := by
      symm
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [hkill j hj, comp_zero]
      · simp
    _ = q := hsum.symm

/-- The direct sum of morphisms between the corresponding summands
of two finite bicones. -/
def biconeSummandMap
    {I : Type*} [Fintype I] {S T : I → Representations.{u} P}
    (b : Bicone S) (c : Bicone T) (f : ∀ i, S i ⟶ T i) : b.pt ⟶ c.pt :=
  ∑ i : I, b.π i ≫ f i ≫ c.ι i

@[reassoc]
theorem biconeSummandMap_inclusion
    {I : Type*} [Fintype I] {S T : I → Representations.{u} P}
    (b : Bicone S) (c : Bicone T) (f : ∀ i, S i ⟶ T i) (i : I) :
    b.ι i ≫ biconeSummandMap b c f = f i ≫ c.ι i := by
  classical
  rw [biconeSummandMap, Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp [← Category.assoc]
  · intro k _ hki
    rw [← Category.assoc, bicone_ι_π_ne _ hki.symm, zero_comp]
  · simp

/-- A parabolic operator commuting with the projection onto the selected
summand restricts to a morphism on that summand. -/
theorem restrict_to_tempered_summand
    {I : Type*} {S S' : I → Representations.{u} P} (b : Bicone S) (b' : Bicone S') (i : I)
    (a : b.pt ⟶ b'.pt)
    (h : (b.π i ≫ b.ι i) ≫ a = a ≫ (b'.π i ≫ b'.ι i)) :
    ∃ aᵢ : S i ⟶ S' i, b.ι i ≫ a = aᵢ ≫ b'.ι i := by
  classical
  refine ⟨b.ι i ≫ a ≫ b'.π i, ?_⟩
  have he : b.ι i ≫ b.π i = 𝟙 (S i) := by simp
  simpa only [← Category.assoc, he, Category.id_comp] using congrArg (fun f ↦ b.ι i ≫ f) h

/-- Naturality on the tempered coefficient gives the two equivalent
descriptions of the full operator projected onto the selected image. -/
theorem project_to_tempered_summand
    {I : Type*} {S S' : I → Representations.{u} P} (b : Bicone S) (b' : Bicone S') (i : I)
    (f : b.pt ⟶ b'.pt)
    (h : (b.π i ≫ b.ι i) ≫ f = f ≫ (b'.π i ≫ b'.ι i)) :
    let a := b.ι i ≫ f ≫ b'.π i
    b.ι i ≫ f = a ≫ b'.ι i ∧ f ≫ b'.π i = b.π i ≫ a := by
  intro a
  have hi : b.ι i ≫ b.π i = 𝟙 (S i) := by simp
  have hi' : b'.ι i ≫ b'.π i = 𝟙 (S' i) := by simp
  constructor
  · have he := congrArg (fun f ↦ b.ι i ≫ f) h
    simpa only [a, ← Category.assoc, hi, Category.id_comp] using he
  · calc
      f ≫ b'.π i = (f ≫ (b'.π i ≫ b'.ι i)) ≫ b'.π i := by
        rw [Category.assoc, Category.assoc, hi', Category.comp_id]
      _ = ((b.π i ≫ b.ι i) ≫ f) ≫ b'.π i := congrArg (fun g ↦ g ≫ b'.π i) h.symm
      _ = b.π i ≫ a := by simp only [a, Category.assoc]

/-- For the tempered sum at the initial parameter, extend the selected
long quotient by the projection onto the selected summand. The extended
quotient is identified with the originally prescribed quotient, with
equality of the maps from the whole induced module. -/
theorem exists_prescribedQuotientIso_of_selected_longImage
    {I : Type*} [Fintype I] {S W : I → Representations.{u} P} (b : Bicone S) (hb : b.IsBilimit)
    {J : Representations.{u} P} (q : b.pt ⟶ J) (hq : Function.Surjective (linearMap q))
    (hJ : J.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (δ : CompactType A₀) (hδ : δ.Occurs J.coaction)
    (hm : letI := δ.action; letI := b.pt.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) b.pt.V) = 1)
    (a : ∀ i, δ.Occurs (S i).coaction → (S i ⟶ W i))
    (ha : ∀ i (h : δ.Occurs (S i).coaction),
      (intertwinerImage (a i h)).IsIrreducible ∧ δ.Occurs (intertwinerImage (a i h)).coaction) :
    ∃ (i : I) (h : δ.Occurs (S i).coaction),
      (∀ j, δ.Occurs (S j).coaction → j = i) ∧
      ∃ E : intertwinerImage (a i h) ≅ J,
        (b.π i ≫ intertwinerToImage (a i h) ≫ E.hom = q) ∧
        (linearMap (b.π i ≫ a i h)).ker = (linearMap q).ker := by
  classical
  obtain ⟨i, h, hu, _, _⟩ := prescribedQuotient_selects_summand b hb q hq hJ hred δ hδ hm
  have hp : Function.Surjective (linearMap (b.π i)) := by
    intro v
    refine ⟨linearMap (b.ι i) v, ?_⟩
    have he : b.ι i ≫ b.π i = 𝟙 (S i) := by simp
    exact LinearMap.congr_fun (congrArg linearMap he) v
  let p := b.π i ≫ intertwinerToImage (a i h)
  have hps : Function.Surjective (linearMap p) := (intertwinerToImage_surjective (a i h)).comp hp
  obtain ⟨E, hE⟩ := exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    p q hps hq (ha i h).1 hJ hred δ.action (ha i h).2 hδ hm
  refine ⟨i, h, hu, E, by simpa only [p, Category.assoc] using hE, ?_⟩
  have hEinj : Function.Injective (linearMap E.hom) := by
    apply Function.LeftInverse.injective (g := linearMap E.inv)
    intro x
    exact LinearMap.congr_fun (congrArg linearMap E.hom_inv_id) x
  ext v
  simp only [LinearMap.mem_ker, linearMap_comp, LinearMap.comp_apply]
  have hImage (x : (S i).V) : linearMap (intertwinerToImage (a i h)) x = 0 ↔
      linearMap (a i h) x = 0 := by
    change x ∈ (linearMap (intertwinerToImage (a i h))).ker ↔ x ∈ (linearMap (a i h)).ker
    rw [ker_intertwinerToImage]
  have hqv : linearMap E.hom (linearMap (intertwinerToImage (a i h)) (linearMap (b.π i) v)) =
      linearMap q v := LinearMap.congr_fun (congrArg linearMap hE) v
  rw [← hqv, ← hImage, ← map_zero (linearMap E.hom)]
  exact hEinj.eq_iff.symm

end ClassicalFPP.Representations

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- A finite tempered decomposition in the inducing Levi induces the
corresponding decomposition of the ordinary algebraic module. -/
def parameterFunctor_tempered_bilimit
    (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {I : Type*} [Fintype I] {Z : I → Representations.{u} L} (b : Bicone Z) (hb : b.IsBilimit) :
    ((N.parameterFunctor χ hP).mapBicone b).IsBilimit := by
  classical
  let F := N.parameterFunctor χ hP
  change (F.mapBicone b).IsBilimit
  refine isBilimitOfTotal _ ?_
  change (∑ i : I, F.map (b.π i) ≫ F.map (b.ι i)) = 𝟙 (F.obj b.pt)
  simp_rw [← F.map_comp]
  erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]

/-- The finite direct-sum conclusion of the tempered decomposition
theorem for the indicated actual ordinary module at zero. A witness is
supplied only for a datum in the scope of the real Knapp–Stein theorem. -/
def KnappSteinTemperedDecomposition {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {a : Type u} [AddCommGroup a] [Module ℂ a] (S : SplitData N a) (Z : Representations.{u} L) : Prop :=
  ∃ (d : ℕ) (U : Fin d → Representations.{u} P) (b : Bicone U),
    Nonempty b.IsBilimit ∧ (∀ i, (U i).IsIrreducible) ∧
      Nonempty (((N.parameterFunctor (S.character 0) hP).obj Z) ≅ b.pt)

/-- After induction in stages, one finite decomposition on the
intermediate Levi gives the ambient decomposition at every parameter.
Each ambient inclusion and projection is induced by the same map of
the intermediate coefficient. -/
theorem parameterFunctor_exists_tempered_bicone
    {D k : Type u} [CommRing D] [HopfAlgebra ℂ D] [LieRing k] [LieAlgebra ℂ k]
    {Q : GKCoordinates D k} [Q.Presentation] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P Q) (M : NormalizedData Q L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    {a : Type u} [AddCommGroup a] [Module ℂ a] (S : SplitData M a) (Z : Representations.{u} L)
    (hKS : KnappSteinTemperedDecomposition M hQ S Z)
    {Λ : Type*} (χ : Λ → PairCharacter N.parabolicData.parabolicPair)
    (X : Λ → Representations.{u} P)
    (hs : ∀ v, Nonempty (X v ≅ (N.parameterFunctor (χ v) hP).obj
      ((M.parameterFunctor (S.character 0) hQ).obj Z))) :
    ∃ (d : ℕ) (U : Fin d → Representations.{u} Q) (b : Bicone U),
      (∀ i, (U i).IsIrreducible) ∧
      ∃ e : ∀ v, X v ≅ ((N.parameterFunctor (χ v) hP).mapBicone b).pt,
        ∀ v, Nonempty (((N.parameterFunctor (χ v) hP).mapBicone b).IsBilimit) := by
  obtain ⟨d, U, b, ⟨hb⟩, hU, ⟨E⟩⟩ := hKS
  let e (v : Λ) := Classical.choice (hs v) ≪≫ (N.parameterFunctor (χ v) hP).mapIso E
  exact ⟨d, U, b, hU, e, fun v ↦ ⟨N.parameterFunctor_tempered_bilimit (χ v) hP b hb⟩⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.SectionThree

universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- The properties of the positive standard long operator used in the
deformation. The kernel is the unique maximal proper pair submodule of
the standard module. Existence and retention of lowest compact types
are the Langlands--Vogan input (AVTV, Proposition 6.6(2)). -/
structure PositiveLanglandsImage (D : CompactWeightData P)
    {X W : Representations.{u} P.pairCoordinates} (a : X ⟶ W) : Prop where
  irreducible : (Representations.intertwinerImage a).IsIrreducible
  admissible : HasFiniteMultiplicities (Representations.intertwinerImage a).coaction
  uniqueKernel : ∀ {Y : Representations.{u} P.pairCoordinates} (q : X ⟶ Y),
    Function.Surjective (Representations.linearMap q) → Y.IsIrreducible →
      (Representations.linearMap a).ker = (Representations.linearMap q).ker
  existsLowest : ∃ σ, D.IsLowest X.coaction σ
  retainsLowest : ∀ σ, D.IsLowest X.coaction σ →
    σ.Occurs (Representations.intertwinerImage a).coaction

namespace PositiveLanglandsImage

variable {D : CompactWeightData P} {X W Y : Representations.{u} P.pairCoordinates} {a : X ⟶ W}

/-- The positive standard image can be viewed in the full opposite
induction by composing with the injective map of the inducing summand. -/
theorem comp_injective (ha : PositiveLanglandsImage D a) (i : W ⟶ Y)
    (hi : Function.Injective (Representations.linearMap i)) : PositiveLanglandsImage D (a ≫ i) := by
  obtain ⟨e, _⟩ := Representations.exists_intertwinerImageIso_of_factorization (𝟙 X) a i
    (by rw [Representations.linearMap_id]; exact Function.surjective_id) hi
  let W₁ := Representations.intertwinerImage (a ≫ i)
  let W₀ := Representations.intertwinerImage a
  have e' : W₁ ≅ W₀ := by simpa only [W₁, W₀, Category.id_comp] using e
  letI := W₀.coaction
  letI := W₁.coaction
  let l := Representations.toComoduleHom (Representations.morphism_intertwines e'.hom)
  let r := Representations.toComoduleHom (Representations.morphism_intertwines e'.inv)
  have hr : Function.LeftInverse r l := fun v ↦
    LinearMap.congr_fun (congrArg Representations.linearMap e'.hom_inv_id) v
  have hl : Function.RightInverse r l := fun v ↦
    LinearMap.congr_fun (congrArg Representations.linearMap e'.inv_hom_id) v
  have hk : (Representations.linearMap (a ≫ i)).ker = (Representations.linearMap a).ker := by
    ext v
    change Representations.linearMap i (Representations.linearMap a v) = 0 ↔ Representations.linearMap a v = 0
    rw [← map_zero (Representations.linearMap i), hi.eq_iff]
  refine ⟨?_, ?_, fun q hq hY ↦ hk.trans (ha.uniqueKernel q hq hY), ha.existsLowest, ?_⟩
  · letI : Nontrivial W₀.V := ha.irreducible.1
    refine ⟨(Function.LeftInverse.injective hl).nontrivial, fun S hS ↦ ?_⟩
    have hs : ∀ Z v, v ∈ S.map l → W₀.action Z v ∈ S.map l := by
      intro Z v hv
      obtain ⟨w, hw, rfl⟩ := TauCeti.Subcomodule.mem_map.mp hv
      exact TauCeti.Subcomodule.mem_map.mpr ⟨W₁.action Z w, hS Z w hw,
        (Representations.morphism_intertwines e'.hom).1 Z w⟩
    rcases ha.irreducible.2 (S.map l) hs with hb | ht
    · left
      apply le_antisymm _ bot_le
      intro v hv
      have h := TauCeti.Subcomodule.mem_map_of_mem l hv
      rw [hb, TauCeti.Subcomodule.mem_bot] at h
      exact TauCeti.Subcomodule.mem_bot.mpr (hr.injective (h.trans (map_zero l).symm))
    · right
      apply le_antisymm le_top
      intro v _
      have h : l v ∈ S.map l := ht.symm ▸ TauCeti.Subcomodule.mem_top _
      obtain ⟨w, hw, he⟩ := TauCeti.Subcomodule.mem_map.mp h
      exact hr.injective he ▸ hw
  · intro n τ hτ
    letI := τ
    letI := ha.admissible n τ hτ
    apply Module.Finite.of_surjective (RationalComodule.postcompose r)
    intro f
    refine ⟨RationalComodule.postcompose l f, ?_⟩
    apply Hom.ext
    intro x
    exact hr (f x)
  · intro δ hδ
    exact (compactType_occurs_iff_of_bijectiveRationalHom W₁.coaction W₀.coaction l
      ⟨hr.injective, hl.surjective⟩ δ).mpr (ha.retainsLowest δ hδ)

/-- A lowest type of the prescribed quotient is already lowest in the
standard module. Indeed its cost is bounded above by that of a lowest
standard type, which survives the long operator. The isomorphism with
the prescribed quotient is induced by equality of the actual kernels. -/
theorem sourceLowest_of_quotient (ha : PositiveLanglandsImage D a)
    (q : X ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (hY : Y.IsIrreducible) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (δ : CompactType A₀) (hδ : D.IsLowest Y.coaction δ) : D.IsLowest X.coaction δ := by
  obtain ⟨e, _⟩ := Representations.exists_quotientIso_of_ker_eq (Representations.intertwinerToImage a) q
    (Representations.intertwinerToImage_surjective a) hq
    ((Representations.ker_intertwinerToImage a).trans (ha.uniqueKernel q hq hY))
  let k := Representations.toComoduleHom (Representations.morphism_intertwines e.hom)
  have hk : Function.Bijective k := by
    constructor
    · intro x y h
      have h₁ (z : (Representations.intertwinerImage a).V) :
          Representations.linearMap e.inv (k z) = z :=
        LinearMap.congr_fun (congrArg Representations.linearMap e.hom_inv_id) z
      rw [← h₁ x, ← h₁ y, h]
    · intro y
      exact ⟨Representations.linearMap e.inv y,
        LinearMap.congr_fun (congrArg Representations.linearMap e.inv_hom_id) y⟩
  have h: D.IsLowest (Representations.intertwinerImage a).coaction δ :=
    (isLowest_iff_of_bijectiveRationalHom D (Representations.intertwinerImage a).coaction Y.coaction k hk δ).mpr hδ
  obtain ⟨hI, μ, hμ, hmin⟩ := h
  obtain ⟨σ, hσ⟩ := ha.existsLowest
  have hσI := ha.retainsLowest σ hσ
  obtain ⟨_, β, hβ, hminX⟩ := hσ
  letI := δ.action
  letI := X.coaction
  letI := (Representations.intertwinerImage a).coaction
  obtain ⟨j, hj⟩ := hI
  obtain ⟨l, hl⟩ := RationalComodule.postcompose_surjective hred
    (Representations.toComoduleHom (Representations.morphism_intertwines (Representations.intertwinerToImage a)))
    (Representations.intertwinerToImage_surjective a) j
  have hl₀ : l.toLinearMap ≠ 0 := by
    intro hzero
    have hl₁ : l = 0 := Hom.ext fun x ↦ by
      rw [Hom.zero_apply]
      change l.toLinearMap x = 0
      simpa only [LinearMap.zero_apply] using LinearMap.congr_fun hzero x
    have hj₀ : j = 0 := by simpa only [hl₁, map_zero] using hl.symm
    exact hj (congrArg (fun f ↦ f.toLinearMap) hj₀)
  exact ⟨⟨l, hl₀⟩, μ, hμ, fun γ ν hγ hν ↦ (hmin σ β hσI hβ).trans (hminX γ ν hγ hν)⟩

end PositiveLanglandsImage

end ClassicalFPP.SectionThree
