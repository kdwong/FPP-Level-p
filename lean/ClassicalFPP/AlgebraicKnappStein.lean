import ClassicalFPP.PairCategory
import ClassicalFPP.PairSubquotients
import ClassicalFPP.SeparatingPointRestriction

/-! Regular values of the normalized Knapp–Stein operators in the category of
algebraic joint modules. The operators and their composition law are external input. -/

noncomputable section

open CategoryTheory Representation
open ClassicalFPP.RationalComodule

namespace ClassicalFPP

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

namespace Representations

/-- Restrict a pair morphism to the action of the indicated compact points. -/
def restrictMorphism {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    {X Y : Representations.{u} P} (f : X ⟶ Y) :
    IntertwiningMap ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation Y.coaction).comp κ) :=
  ⟨linearMap f, fun k ↦ LinearMap.ext fun v ↦
    (atPoint_natural (κ k).ofConv (linearMap f) (morphism_intertwines f).2.symm v).symm⟩

@[simp] theorem restrictMorphism_id {K : Type*} [Group K]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (X : Representations.{u} P) :
    restrictMorphism κ (𝟙 X) = IntertwiningMap.id ((pointRepresentation X.coaction).comp κ) := by
  ext v
  rfl

@[simp] theorem restrictMorphism_comp {K : Type*} [Group K]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) {X Y Z : Representations.{u} P} (f : X ⟶ Y) (h : Y ⟶ Z) :
    restrictMorphism κ (f ≫ h) = (restrictMorphism κ h).comp (restrictMorphism κ f) := by
  ext v
  rfl

/-- On a separating family of compact points, compact and Lie equivariance
give a morphism of algebraic joint modules, with the same linear map. -/
def ofCompactIntertwiner {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv)) {X Y : Representations.{u} P}
    (f : IntertwiningMap ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation Y.coaction).comp κ))
    (hf : ∀ z v, f (X.action z v) = Y.action z (f v)) : X ⟶ Y :=
  ofMap f.toLinearMap ⟨hf, (colinear_of_separatingPoints (fun k ↦ (κ k).ofConv) hκ
    f.toLinearMap (fun k v ↦ f.isIntertwining _ _ k v)).symm⟩

@[simp] theorem restrictMorphism_ofCompactIntertwiner {K : Type*} [Group K]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv))
    {X Y : Representations.{u} P}
    (f : IntertwiningMap ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation Y.coaction).comp κ))
    (hf : ∀ z v, f (X.action z v) = Y.action z (f v)) :
    restrictMorphism κ (ofCompactIntertwiner κ hκ f hf) = f := by
  ext v
  rfl

/-- The map induced by an algebraic morphism on the multiplicity of a
compact type. Its action is postcomposition with the given morphism. -/
def compactMultiplicityMap {K F : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K F)
    {X Y : Representations.{u} P} (f : X ⟶ Y) :
    τ.IntertwiningMap ((pointRepresentation X.coaction).comp κ) →ₗ[ℂ]
      τ.IntertwiningMap ((pointRepresentation Y.coaction).comp κ) :=
  IntertwiningMap.llcomp τ _ _ (restrictMorphism κ f)

@[simp] theorem compactMultiplicityMap_comp
    {K F : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K F)
    {X Y Z : Representations.{u} P} (f : X ⟶ Y) (h : Y ⟶ Z) :
    compactMultiplicityMap κ τ (f ≫ h) =
      (compactMultiplicityMap κ τ h).comp (compactMultiplicityMap κ τ f) := by
  apply LinearMap.ext
  intro b
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  rfl

/-- The image of a morphism with the inherited Lie action and compact coaction. -/
abbrev intertwinerImage {X Y : Representations.{u} P} (f : X ⟶ Y) : Representations.{u} P :=
  (stableImage (morphism_intertwines f)).asGK

/-- The long operator as a surjective morphism onto its algebraic image. -/
def intertwinerToImage {X Y : Representations.{u} P} (f : X ⟶ Y) : X ⟶ intertwinerImage f := by
  let _ := X.coaction
  let _ := Y.coaction
  let I := stableImage (morphism_intertwines f)
  let r : X.V →ₗ[ℂ] I.asGK.V := (linearMap f).codRestrict I.carrier.carrier
    (fun v ↦ TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩)
  refine ofMap r (intertwines_of_injective_comp I.inclusion_intertwines Subtype.val_injective ?_)
  exact morphism_intertwines f

theorem intertwinerToImage_surjective {X Y : Representations.{u} P} (f : X ⟶ Y) :
    Function.Surjective (linearMap (intertwinerToImage f)) := by
  let _ := X.coaction
  let _ := Y.coaction
  intro y
  obtain ⟨v, hv⟩ := TauCeti.Comodule.Hom.mem_range.mp y.property
  exact ⟨v, Subtype.ext hv⟩

theorem ker_intertwinerToImage {X Y : Representations.{u} P} (f : X ⟶ Y) :
    (linearMap (intertwinerToImage f)).ker = (linearMap f).ker := by
  ext v
  simp only [LinearMap.mem_ker]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- Two surjective pair morphisms with the same kernel induce the
unique identification of their targets commuting with the quotient maps. -/
theorem exists_quotientIso_of_ker_eq {X Y Z : Representations.{u} P}
    (f : X ⟶ Y) (g : X ⟶ Z) (hf : Function.Surjective (linearMap f))
    (hg : Function.Surjective (linearMap g)) (hk : (linearMap f).ker = (linearMap g).ker) :
    ∃ e : Y ≅ Z, f ≫ e.hom = g := by
  let e := (linearMap f).quotKerEquivOfSurjective hf
  let l := ((linearMap f).ker.liftQ (linearMap g) hk.le).comp e.symm.toLinearMap
  have hl : l.comp (linearMap f) = linearMap g := by
    ext v
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe, e,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  let a := ofMap l (intertwines_of_comp_surjective (morphism_intertwines f) hf
    (hl ▸ morphism_intertwines g))
  have ha : Function.Bijective (linearMap a) := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨x, rfl⟩ := hf y
      have hx : linearMap g x = 0 := by
        rw [← LinearMap.congr_fun hl x]
        exact LinearMap.mem_ker.mp hy
      exact (Submodule.mem_bot (R := ℂ)).mpr (LinearMap.mem_ker.mp (hk.symm ▸ LinearMap.mem_ker.mpr hx))
    · intro z
      obtain ⟨x, rfl⟩ := hg z
      exact ⟨linearMap f x, LinearMap.congr_fun hl x⟩
  exact ⟨isoOfBijective a ha, hom_ext hl⟩

/-- An isomorphism before or after an operator preserves its image.
Only surjectivity before and injectivity after are needed. -/
theorem exists_intertwinerImageIso_of_factorization {X X' Y' Y : Representations.{u} P}
    (p : X ⟶ X') (b : X' ⟶ Y') (i : Y' ⟶ Y)
    (hp : Function.Surjective (linearMap p)) (hi : Function.Injective (linearMap i)) :
    ∃ e : intertwinerImage (p ≫ b ≫ i) ≅ intertwinerImage b,
      intertwinerToImage (p ≫ b ≫ i) ≫ e.hom = p ≫ intertwinerToImage b := by
  apply exists_quotientIso_of_ker_eq
  · exact intertwinerToImage_surjective _
  · exact (intertwinerToImage_surjective b).comp hp
  · rw [ker_intertwinerToImage]
    ext x
    change linearMap i (linearMap b (linearMap p x)) = 0 ↔
      linearMap (intertwinerToImage b) (linearMap p x) = 0
    have h : linearMap (intertwinerToImage b) (linearMap p x) = 0 ↔
        linearMap b (linearMap p x) = 0 := by
      change linearMap p x ∈ (linearMap (intertwinerToImage b)).ker ↔
        linearMap p x ∈ (linearMap b).ker
      rw [ker_intertwinerToImage]
    rw [h, ← map_zero (linearMap i), hi.eq_iff]

/-- Taking the algebraic image of a pair morphism commutes with
restriction to the compact points. The comparison preserves the image
vector in the original target. -/
def intertwinerImageRestrictEquiv {K : Type*} [Group K]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) {X Y : Representations.{u} P} (f : X ⟶ Y) :
    (restrictMorphism κ f).range.toRepresentation.Equiv
      ((pointRepresentation (intertwinerImage f).coaction).comp κ) := by
  letI := X.coaction
  letI := Y.coaction
  let W := stableImage (morphism_intertwines f)
  let a := restrictMorphism κ f
  have he : a.range.toSubmodule = W.carrier.carrier :=
    (TauCeti.Comodule.Hom.range_toSubmodule (toComoduleHom (morphism_intertwines f))).symm
  let E := LinearEquiv.ofEq _ _ he
  refine Representation.Equiv.mk (ρ := a.range.toRepresentation)
    (σ := (pointRepresentation W.asGK.coaction).comp κ) E
    (fun k ↦ LinearMap.ext fun w ↦ ?_)
  apply Subtype.ext
  exact atPoint_natural (κ k).ofConv W.inclusion W.inclusion_intertwines.2.symm (E w)

end Representations

/-- The regular values supplied by normalized Knapp–Stein theory, II,
Lemma 8.3 and Theorem 8.4. The modules `S z i` are the normalized ordinary
induced joint modules at parameter `z` for parabolics with a common Levi
(or their specified Weyl identifications). The composition law is the
regular specialization of the meromorphic identity. At reducibility
parameters the datum may contain a long operator without its inverse. -/
structure AlgebraicKnappSteinFamily {Λ ι : Type*} (S : Λ → ι → Representations.{u} P) where
  regular : Λ → ι → ι → Prop
  operator : ∀ z i j, regular z i j → (S z i ⟶ S z j)
  diagonal : ∀ z i, regular z i i
  identity : ∀ z i, operator z i i (diagonal z i) = 𝟙 (S z i)
  cocycle : ∀ z i j k (hij : regular z i j) (hjk : regular z j k) (hik : regular z i k),
    operator z i k hik = operator z i j hij ≫ operator z j k hjk

namespace AlgebraicKnappSteinFamily

variable {Λ ι : Type*} {S : Λ → ι → Representations.{u} P}

/-- The compact specialization of rank-one restriction and composition
in Knapp--Stein II, Proposition 7.5 and Theorem 8.4. For associated flags,
the compact matrix depends only on the parameters of the crossed roots.
The changes of continuous parameter on the source and target are identified
by their compact coactions and inducing evaluations. The predicate
records this additional assertion about a family; a cocycle alone does
not imply it. -/
def CompactInvariantOfCrossedParameters {I W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : AlgebraicKnappSteinFamily S)
    (grade : ι → I → ℝ) (parameter : Λ → I → ℝ)
    (ev : ∀ v a, (S v a).V →ₗ[ℂ] W) : Prop :=
  ∀ v v' a b (h : F.regular v a b) (h' : F.regular v' a b),
    (∀ p q, grade a p < grade a q → grade b q < grade b p →
      parameter v q - parameter v p = parameter v' q - parameter v' p) →
    letI := (S v a).coaction
    letI := (S v' a).coaction
    letI := (S v b).coaction
    letI := (S v' b).coaction
    ∀ (j₁ : TauCeti.Comodule.Hom ℂ A (S v a).V (S v' a).V)
      (j₂ : TauCeti.Comodule.Hom ℂ A (S v b).V (S v' b).V),
      (∀ x, ev v' a (j₁ x) = ev v a x) →
      (∀ x, ev v' b (j₂ x) = ev v b x) →
      ∀ x, Representations.linearMap (F.operator v' a b h') (j₁ x) =
        j₂ (Representations.linearMap (F.operator v a b h) x)

/-- When regularity is inherited by composition, regular values on
adjacent parabolics suffice for all forward pairs of a finite sequence. -/
theorem regular_of_adjacent (F : AlgebraicKnappSteinFamily S)
    (hcomp : ∀ z i j k, F.regular z i j → F.regular z j k → F.regular z i k)
    (z : Λ) {l : ℕ} (p : Fin (l + 1) → ι)
    (hstep : ∀ a : Fin l, F.regular z (p a.castSucc) (p a.succ))
    (a b : Fin (l + 1)) (hab : a ≤ b) : F.regular z (p a) (p b) := by
  generalize hb : b.val = k
  induction k generalizing b with
  | zero =>
    have he : a = b := Fin.ext (by omega)
    subst b
    exact F.diagonal z (p a)
  | succ k ih =>
    by_cases e : a = b
    · subst b
      exact F.diagonal z (p a)
    · let c : Fin l := ⟨k, by have := b.isLt; omega⟩
      have hcb : c.succ = b := Fin.ext (by simpa only [Fin.val_succ, c] using hb.symm)
      have hac : a ≤ c.castSucc := by
        have hlt : a.val < b.val := Fin.val_fin_lt.mpr (lt_of_le_of_ne hab e)
        change a.val ≤ k
        omega
      have h1 := ih c.castSucc hac rfl
      have h2 := hcb ▸ hstep c
      exact hcomp z _ _ _ h1 h2

/-- A sorting operator is invertible if the operators in both directions
have regular values on the entire joint module. -/
def exchangeIso (F : AlgebraicKnappSteinFamily S) (z : Λ) (i j : ι)
    (hij : F.regular z i j) (hji : F.regular z j i) : S z i ≅ S z j where
  hom := F.operator z i j hij
  inv := F.operator z j i hji
  hom_inv_id := (F.cocycle z i j i hij hji (F.diagonal z i)).symm.trans (F.identity z i)
  inv_hom_id := (F.cocycle z j i j hji hij (F.diagonal z j)).symm.trans (F.identity z j)

/-- The formula after sorting both the source and the target, with
composition in the category of algebraic joint modules. -/
theorem factor_through_sorted (F : AlgebraicKnappSteinFamily S) (z : Λ) (i p q j : ι)
    (hip : F.regular z i p) (hpq : F.regular z p q)
    (hqj : F.regular z q j) (hpj : F.regular z p j) (hij : F.regular z i j) :
    F.operator z i j hij =
      F.operator z i p hip ≫ F.operator z p q hpq ≫ F.operator z q j hqj := by
  rw [F.cocycle z i p j hip hpj hij, F.cocycle z p q j hpq hqj hpj]

/-- Naturality with the projections onto a fixed inducing summand
restricts the normalized cocycle to that summand. -/
def selectedSummand (F : AlgebraicKnappSteinFamily S) (U : Λ → ι → Representations.{u} P)
    (inc : ∀ z i, U z i ⟶ S z i) (pr : ∀ z i, S z i ⟶ U z i)
    (hs : ∀ z i, inc z i ≫ pr z i = 𝟙 (U z i))
    (hn : ∀ z i j (h : F.regular z i j),
      (pr z i ≫ inc z i) ≫ F.operator z i j h = F.operator z i j h ≫ (pr z j ≫ inc z j)) :
    AlgebraicKnappSteinFamily U where
  regular := F.regular
  operator z i j h := inc z i ≫ F.operator z i j h ≫ pr z j
  diagonal := F.diagonal
  identity z i := by rw [F.identity z i, Category.id_comp, hs z i]
  cocycle z i j k hij hjk hik := by
    have he : inc z i ≫ F.operator z i j hij ≫ pr z j ≫ inc z j =
        inc z i ≫ F.operator z i j hij := by
      calc
        _ = inc z i ≫ ((pr z i ≫ inc z i) ≫ F.operator z i j hij) := by
          rw [hn]
        _ = inc z i ≫ F.operator z i j hij := by
          rw [← Category.assoc, ← Category.assoc, hs, Category.id_comp]
    rw [F.cocycle z i j k hij hjk hik]
    simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ F.operator z j k hjk ≫ pr z k) he.symm

/-- On the chosen summand, the specialized operator is a restriction
of the original algebraic morphism. -/
theorem selectedSummand_operator_inclusion (F : AlgebraicKnappSteinFamily S)
    (U : Λ → ι → Representations.{u} P)
    (inc : ∀ z i, U z i ⟶ S z i) (pr : ∀ z i, S z i ⟶ U z i)
    (hs : ∀ z i, inc z i ≫ pr z i = 𝟙 (U z i))
    (hn : ∀ z i j (h : F.regular z i j),
      (pr z i ≫ inc z i) ≫ F.operator z i j h = F.operator z i j h ≫ (pr z j ≫ inc z j))
    (z : Λ) (i j : ι) (h : F.regular z i j) :
    (F.selectedSummand U inc pr hs hn).operator z i j h ≫ inc z j = inc z i ≫ F.operator z i j h := by
  change (inc z i ≫ F.operator z i j h ≫ pr z j) ≫ inc z j = _
  calc
    _ = inc z i ≫ (F.operator z i j h ≫ (pr z j ≫ inc z j)) := by simp only [Category.assoc]
    _ = inc z i ≫ ((pr z i ≫ inc z i) ≫ F.operator z i j h) := by rw [← hn z i j h]
    _ = _ := by rw [← Category.assoc, ← Category.assoc, hs, Category.id_comp]

/-- The Langlands image input compares the image of the regular long
operator with an independently specified irreducible quotient. -/
abbrev HasLanglandsImage (F : AlgebraicKnappSteinFamily S) (z : Λ) (i j : ι)
    (hij : F.regular z i j) (J : Representations.{u} P) : Prop :=
  Nonempty (Representations.intertwinerImage (F.operator z i j hij) ≅ J)

end AlgebraicKnappSteinFamily

end ClassicalFPP
