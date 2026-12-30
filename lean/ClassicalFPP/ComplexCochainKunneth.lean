import SharedGK.Modules.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.NatAntidiagonal

/-! The tensor product of cochain complexes over the complex field. -/

noncomputable section

open CategoryTheory Category Limits HomologicalComplex
open scoped MonoidalCategory

namespace ClassicalFPP

private abbrev CochainVectorSpace := ModuleCat ℂ
private abbrev VectorCochainComplex := CochainComplex (CochainVectorSpace) ℕ
private abbrev tensorBifunctor := MonoidalCategory.tensoringLeft (CochainVectorSpace)

local notation "cochainShape" => ComplexShape.up ℕ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance cochainNatTensorSigns : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) ↦ (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by
    change (p + r) + 1 = q + r
    omega
  add_rel p q r (hpq : p + 1 = q) := by
    change (r + p) + 1 = r + q
    omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_add, pow_one, mul_neg, mul_one]

private abbrev cochainTensorTotal (K L : VectorCochainComplex) :=
  mapBifunctor K L (tensorBifunctor) (cochainShape)

private abbrev cochainTensorDegreeIndex (n : ℕ) :
    {p : ℕ × ℕ // p.1 + p.2 = n} ≃ {p // p ∈ Finset.antidiagonal n} where
  toFun p := ⟨p.val, Finset.mem_antidiagonal.mpr p.property⟩
  invFun p := ⟨p.val, Finset.mem_antidiagonal.mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev cochainTensorSummand (K L : VectorCochainComplex) (p : ℕ × ℕ) : CochainVectorSpace :=
  (tensorBifunctor.obj (K.X p.1)).obj (L.X p.2)

/-- A total degree of a tensor complex is the finite product of the tensor
terms in complementary degrees. -/
def complexCochainTensorDegreeIso (K L : VectorCochainComplex) (n : ℕ) :
    (cochainTensorTotal K L).X n ≅ ModuleCat.of ℂ
      (∀ p : {p // p ∈ Finset.antidiagonal n}, cochainTensorSummand K L p.val) := by
  let I := {p : ℕ × ℕ // p.1 + p.2 = n}
  let E := cochainTensorDegreeIndex n
  let V := fun p : I ↦ cochainTensorSummand K L p.val
  letI : Fintype I := Fintype.ofEquiv _ E.symm
  change (∐ V) ≅ _
  exact ModuleCat.coprodIsoDirectSum V ≪≫
    ((DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p)).trans
      (LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E)).toModuleIso

@[reassoc]
theorem ι_complexCochainTensorDegreeIso_hom (K L : VectorCochainComplex) (a b n : ℕ) (h : a + b = n) :
    ιMapBifunctor K L (tensorBifunctor) (cochainShape) a b n h ≫ (complexCochainTensorDegreeIso K L n).hom =
      ModuleCat.ofHom (LinearMap.single ℂ (fun p : {p // p ∈ Finset.antidiagonal n} ↦
        (cochainTensorSummand K L p.val : Type)) ⟨(a,b), Finset.mem_antidiagonal.mpr h⟩) := by
  let I := {p : ℕ × ℕ // p.1 + p.2 = n}
  let E := cochainTensorDegreeIndex n
  let V := fun p : I ↦ cochainTensorSummand K L p.val
  letI : Fintype I := Fintype.ofEquiv _ E.symm
  let q : I := ⟨(a,b), h⟩
  change Sigma.ι V q ≫ (ModuleCat.coprodIsoDirectSum V).hom ≫
    ((DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p)).trans
      (LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E)).toModuleIso.hom = _
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E
      (DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p) (DirectSum.lof ℂ I (fun p ↦ V p) q x)) =
    Pi.single (E q) x
  rw [DirectSum.linearEquivFunOnFintype_lof]
  funext p
  change LinearMap.single ℂ (fun t : I ↦ (V t : Type)) q x (E.symm p) =
    LinearMap.single ℂ (fun t : {t // t ∈ Finset.antidiagonal n} ↦
      (cochainTensorSummand K L t.val : Type)) (E q) x p
  simp only [LinearMap.single_apply]
  by_cases hp : p = E q
  · subst p
    calc
      (Pi.single q x : ∀ t : I, (V t : Type)) (E.symm (E q)) = x := by
        change (Pi.single q x : ∀ t : I, (V t : Type)) q = x
        simp only [Pi.single_eq_same]
      _ = _ := by simp only [Pi.single_eq_same]
  · have hn : E.symm p ≠ q := fun he ↦ hp (by rw [← he, E.apply_symm_apply])
    rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hp]

private theorem vectorSpace_injective (V : CochainVectorSpace) : Injective V := by
  constructor
  intro A B g f hf
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
  ext x
  change g.hom (r (f.hom x)) = _
  rw [show r (f.hom x) = x from LinearMap.congr_fun hr x]

/-- The cohomology groups of a complex, with zero differential. -/
abbrev homologyAsCochainComplex (K : VectorCochainComplex) : VectorCochainComplex where
  X n := K.homology n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

private theorem exists_homologyπ_section (K : VectorCochainComplex) (n : ℕ) :
    ∃ s : K.homology n ⟶ K.cycles n, s ≫ K.homologyπ n = 𝟙 _ := by
  obtain ⟨s, hs⟩ := (K.homologyπ n).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance))
  refine ⟨ModuleCat.ofHom s, ?_⟩
  ext x
  exact LinearMap.congr_fun hs x

private def homologyπSection (K : VectorCochainComplex) (n : ℕ) : K.homology n ⟶ K.cycles n :=
  (exists_homologyπ_section K n).choose

@[reassoc]
private theorem homologyπSection_comp (K : VectorCochainComplex) (n : ℕ) :
    homologyπSection K n ≫ K.homologyπ n = 𝟙 _ :=
  (exists_homologyπ_section K n).choose_spec

private def homologyRepresentatives (K : VectorCochainComplex) : homologyAsCochainComplex K ⟶ K where
  f n := homologyπSection K n ≫ K.iCycles n
  comm' i j _ := by
    change (homologyπSection K i ≫ K.iCycles i) ≫ K.d i j = 0 ≫ _
    rw [Category.assoc, K.iCycles_d, comp_zero, zero_comp]

private def zeroDifferentialHomologyData (K : VectorCochainComplex) (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    (K.sc n).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros _ (hd _ _) (hd _ _)

private def zeroDifferentialHomologyIso (K : VectorCochainComplex) (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    K.homology n ≅ K.X n := (zeroDifferentialHomologyData K hd n).homologyIso

@[reassoc]
private theorem zeroDifferentialHomologyIso_comp (K : VectorCochainComplex)
    (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    K.homologyπ n ≫ (zeroDifferentialHomologyIso K hd n).hom = K.iCycles n := by
  let h := zeroDifferentialHomologyData K hd n
  change (K.sc n).homologyπ ≫ h.homologyIso.hom = (K.sc n).iCycles
  have hi := h.cyclesIso_hom_comp_i
  change h.cyclesIso.hom ≫ 𝟙 _ = (K.sc n).iCycles at hi
  exact (h.homologyπ_comp_homologyIso_hom).trans hi

private theorem homologyRepresentatives_quasiIso (K : VectorCochainComplex) :
    QuasiIso (homologyRepresentatives K) := by
  rw [quasiIso_iff]
  intro i
  let L := homologyAsCochainComplex K
  let f := homologyRepresentatives K
  let e := zeroDifferentialHomologyIso L (by intro _ _; rfl) i
  have hmap : cyclesMap f i = L.iCycles i ≫ homologyπSection K i := by
    apply (cancel_mono (K.iCycles i)).mp
    rw [cyclesMap_i, Category.assoc]
    rfl
  have h : homologyMap f i = e.hom := by
    apply (cancel_epi (L.homologyπ i)).mp
    rw [homologyπ_naturality, hmap, Category.assoc, homologyπSection_comp, comp_id]
    exact (zeroDifferentialHomologyIso_comp L (by intro _ _; rfl) i).symm
  rw [quasiIsoAt_iff_isIso_homologyMap, h]
  infer_instance

/-- A complex of vector spaces is homotopy equivalent to the complex
of its cohomology groups with zero differential. The forward map sends
each cohomology class to a chosen representative cycle. -/
def cochainHomologyHomotopyEquiv (K : VectorCochainComplex) : HomotopyEquiv (homologyAsCochainComplex K) K := by
  letI (i : ℕ) : Injective (K.X i) := vectorSpace_injective _
  letI (i : ℕ) : Injective ((homologyAsCochainComplex K).X i) := vectorSpace_injective _
  exact ((CochainComplex.quasiIso_iff_of_injective (homologyRepresentatives K)).mp
    (homologyRepresentatives_quasiIso K)).choose

private theorem totalBifunctorMap_id (K L : VectorCochainComplex) :
    mapBifunctorMap (𝟙 K) (𝟙 L) (tensorBifunctor) (cochainShape) = 𝟙 (cochainTensorTotal K L) := by
  simp [mapBifunctorMap]

private theorem totalBifunctorMap_comp {K K' K'' L L' L'' : VectorCochainComplex}
    (f : K ⟶ K') (g : K' ⟶ K'') (a : L ⟶ L') (b : L' ⟶ L'') :
    mapBifunctorMap (f ≫ g) (a ≫ b) (tensorBifunctor) (cochainShape) =
      mapBifunctorMap f a (tensorBifunctor) (cochainShape) ≫ mapBifunctorMap g b (tensorBifunctor) (cochainShape) := by
  let G := (tensorBifunctor).mapBifunctorHomologicalComplex (cochainShape) (cochainShape)
  simp only [mapBifunctorMap, ← HomologicalComplex₂.total.map_comp]
  change HomologicalComplex₂.total.map ((G.map (f ≫ g)).app L ≫ (G.obj K'').map (a ≫ b)) _ =
    HomologicalComplex₂.total.map
      (((G.map f).app L ≫ (G.obj K').map a) ≫ ((G.map g).app L' ≫ (G.obj K'').map b)) _
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

private def tensorCochainHomotopyEquiv {K K' L L' : VectorCochainComplex}
    (e : HomotopyEquiv K K') (f : HomotopyEquiv L L') :
    HomotopyEquiv (cochainTensorTotal K L) (cochainTensorTotal K' L') where
  hom := mapBifunctorMap e.hom f.hom (tensorBifunctor) (cochainShape)
  inv := mapBifunctorMap e.inv f.inv (tensorBifunctor) (cochainShape)
  homotopyHomInvId := by
    rw [← totalBifunctorMap_comp, ← totalBifunctorMap_id]
    exact (mapBifunctorMapHomotopy₁ e.homotopyHomInvId (f.hom ≫ f.inv) (tensorBifunctor) (cochainShape)).trans
      (mapBifunctorMapHomotopy₂ (𝟙 K) f.homotopyHomInvId (tensorBifunctor) (cochainShape))
  homotopyInvHomId := by
    rw [← totalBifunctorMap_comp, ← totalBifunctorMap_id]
    exact (mapBifunctorMapHomotopy₁ e.homotopyInvHomId (f.inv ≫ f.hom) (tensorBifunctor) (cochainShape)).trans
      (mapBifunctorMapHomotopy₂ (𝟙 K') f.homotopyInvHomId (tensorBifunctor) (cochainShape))

/-- The total complex of the tensors of the cohomology groups is
homotopy equivalent to the total tensor complex of the original
complexes. The maps from both cohomology complexes are chosen cycle
representatives. -/
def cochainTensorHomologyHomotopyEquiv (K L : VectorCochainComplex) :
    HomotopyEquiv (cochainTensorTotal (homologyAsCochainComplex K) (homologyAsCochainComplex L)) (cochainTensorTotal K L) :=
  tensorCochainHomotopyEquiv (cochainHomologyHomotopyEquiv K) (cochainHomologyHomotopyEquiv L)

private theorem tensor_d_eq_zero (K L : VectorCochainComplex) (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) (i j : ℕ) :
    (cochainTensorTotal K L).d i j = 0 := by
  apply mapBifunctor.hom_ext
  intro a b h
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  have ha : (cochainShape).Rel a (a + 1) := rfl
  have hb : (cochainShape).Rel b (b + 1) := rfl
  rw [mapBifunctor.d₁_eq' K L (tensorBifunctor) (cochainShape) ha b j,
    mapBifunctor.d₂_eq' K L (tensorBifunctor) (cochainShape) a hb j]
  simp only [hK, hL, Functor.map_zero, CategoryTheory.Limits.zero_app, zero_comp, smul_zero, add_zero, comp_zero]

/-- The cohomology of the total tensor complex is the coproduct of
`H^a(K) ⊗ H^b(L)` over `a+b=n`. The target is the degree-`n`
object of the total tensor complex on the two graded cohomologies. -/
def complexCochainKunnethIso (K L : VectorCochainComplex) (n : ℕ) :
    (cochainTensorTotal K L).homology n ≅ (cochainTensorTotal (homologyAsCochainComplex K) (homologyAsCochainComplex L)).X n :=
  ((cochainTensorHomologyHomotopyEquiv K L).toHomologyIso n).symm ≪≫
    zeroDifferentialHomologyIso _ (tensor_d_eq_zero _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) n

end ClassicalFPP
