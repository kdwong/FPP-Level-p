import SharedGK.Modules.Basic
import ClassicalFPP.MixedCochainExtension
import ClassicalFPP.MixedLieCochainAction
import ClassicalFPP.MixedLieCochainDifferential
import ClassicalFPP.LieCochainNaturality
import ClassicalFPP.ExteriorDirectSumDeterminant
import ClassicalFPP.ExteriorProductSign

/-! The Chevalley–Eilenberg differential for the exterior product of cochains. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {N T V D : Type*} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup D] [Module ℂ D]

/-- The action of the direct sum on the external tensor product. -/
def productCochainCoefficientAction
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D) :
    N × T →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] D) :=
  ((LinearMap.rTensorHom D).comp ρ₁).coprod ((LinearMap.lTensorHom V).comp ρ₂)

/-- Restriction along the product of two linear maps restricts the
coefficient action in each factor separately. -/
theorem productCochainCoefficientAction_comp_prodMap
    {N' T' : Type*} [AddCommGroup N'] [Module ℂ N'] [AddCommGroup T'] [Module ℂ T']
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (l : N' →ₗ[ℂ] N) (r : T' →ₗ[ℂ] T) :
    (productCochainCoefficientAction ρ₁ ρ₂).comp (l.prodMap r) =
      productCochainCoefficientAction (ρ₁.comp l) (ρ₂.comp r) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rfl

/-- The componentwise bracket on the direct sum. -/
def productCochainBracket
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T) :
    N × T →ₗ[ℂ] N × T →ₗ[ℂ] N × T :=
  ((b₁.compr₂ (LinearMap.inl ℂ N T)).compl₁₂ (LinearMap.fst ℂ N T) (LinearMap.fst ℂ N T)) +
    ((b₂.compr₂ (LinearMap.inr ℂ N T)).compl₁₂ (LinearMap.snd ℂ N T) (LinearMap.snd ℂ N T))

theorem productCochainBracket_apply
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T) (x y : N × T) :
    productCochainBracket b₁ b₂ x y = (b₁ x.1 y.1, b₂ x.2 y.2) := by
  simp [productCochainBracket]

private theorem productCochainBracket_skew
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (x y : N × T) : productCochainBracket b₁ b₂ y x = -productCochainBracket b₁ b₂ x y := by
  simp only [productCochainBracket_apply]
  exact congrArg₂ Prod.mk (h₁ x.1 y.1) (h₂ x.2 y.2)

private theorem productCochainCoefficientAction_inl
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D) (x : N) :
    productCochainCoefficientAction ρ₁ ρ₂ (x, 0) = (ρ₁ x).rTensor D := by
  simp [productCochainCoefficientAction, LinearMap.rTensorHom]

private theorem exteriorAction_zero_endomorphism (c : ℕ) :
    exteriorAction (0 : Module.End ℂ T) c = 0 := by
  classical
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  simp only [LinearMap.compAlternatingMap_apply, exteriorAction_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply (exteriorPower.ιMulti ℂ c).map_coord_zero i
  exact Function.update_self i 0 y

private def factorCochainCoefficient (c : ℕ) (g : Cochain T D c) :
    V →ₗ[ℂ] (⋀[ℂ]^c T →ₗ[ℂ] V ⊗[ℂ] D) :=
  (TensorProduct.mk ℂ V D).compl₁₂ LinearMap.id (exteriorPower.alternatingMapLinearEquiv g)

private theorem mixedCochainRestriction_externalTensorCochain
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c) :
    mixedCochainRestriction (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) a c
        (externalTensorCochain a c f g) =
      (factorCochainCoefficient c g).compAlternatingMap f := by
  apply AlternatingMap.ext
  intro x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  change mixedCochainRestriction (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) a c
    (externalTensorCochain a c f g) x (exteriorPower.ιMulti ℂ c y) = _
  rw [mixedCochainRestriction_apply]
  simp only [Function.comp_def, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [externalTensorCochain_apply_append]
  simp only [LinearMap.compAlternatingMap_apply, factorCochainCoefficient,
    LinearMap.compl₁₂_apply, LinearMap.id_apply, TensorProduct.mk_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- The component of the product differential in bidegree \((a+1,c)\)
is the differential of the first cochain tensored with the second. -/
theorem externalTensorCochain_differential_left
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c) :
    mixedCochainRestriction (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) (a+1) c
      ((differential (productCochainCoefficientAction ρ₁ ρ₂)
          (productCochainBracket b₁ b₂) (a+c) (externalTensorCochain a c f g)).domDomCongr
        (finCongr (Nat.add_right_comm a 1 c).symm)) =
    mixedCochainRestriction (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) (a+1) c
      (externalTensorCochain (a+1) c (differential ρ₁ b₁ a f) g) := by
  let i := LinearMap.inl ℂ N T
  let j := LinearMap.inr ℂ N T
  let ρ := productCochainCoefficientAction ρ₁ ρ₂
  let b := productCochainBracket b₁ b₂
  let Ψ := factorCochainCoefficient (V := V) c g
  let ρ₀ : N →ₗ[ℂ] Module.End ℂ ((⋀[ℂ]^c T) →ₗ[ℂ] (V ⊗[ℂ] D)) :=
    (LinearMap.llcomp ℂ (⋀[ℂ]^c T) (V ⊗[ℂ] D) (V ⊗[ℂ] D)).comp
      ((LinearMap.rTensorHom D).comp ρ₁)
  have hsk (x y : N × T) : b y x = -b x y :=
    productCochainBracket_skew b₁ b₂ h₁ h₂ x y
  have hAct (k : ℕ) (x : N) (u : Cochain (N × T) (V ⊗[ℂ] D) (k+c)) :
      mixedCochainRestriction i j k c (lieDerivative ρ b (i x) (k+c) u) =
        lieDerivative ρ₀ b₁ x k (mixedCochainRestriction i j k c u) := by
    have hd := mixedCochainRestriction_cochainAction i j (ρ (i x)) (b (i x)) (b₁ x) 0
      (fun y ↦ by simp [b, i, productCochainBracket_apply])
      (fun y ↦ by simp [b, i, j, productCochainBracket_apply]) k c u
    have hE : exteriorHomAction (ρ (i x)) 0 c = ρ₀ x := by
      rw [exteriorHomAction, exteriorAction_zero_endomorphism]
      simp [ρ₀, ρ, i, productCochainCoefficientAction_inl]
      ext f y
      simp only [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
    exact hd.trans (by rw [lieDerivative, hE])
  have hf : externalTensorCochain a c f g ∈
      transverseCochainFiltration i.range (a+c) c := by
    apply mixedCochainExtension_mem_filtration
    rintro _ ⟨x, rfl⟩
    rfl
  have hd := mixedCochainRestriction_differential i j i.range
    (fun x ↦ ⟨x, rfl⟩) c ρ b ρ₀ b₁ hsk h₁ (fun k x u _ ↦ hAct k x u)
    a (externalTensorCochain a c f g) hf
  have hn := differential_natural ρ₀ b₁ ρ₁ b₁ h₁ h₁ LinearMap.id Ψ
    (fun _ _ ↦ rfl) (fun x v ↦ by
      apply LinearMap.ext
      intro y
      change (ρ₁ x v) ⊗ₜ[ℂ] exteriorPower.alternatingMapLinearEquiv g y =
        (ρ₁ x).rTensor D (v ⊗ₜ[ℂ] exteriorPower.alternatingMapLinearEquiv g y)
      exact (LinearMap.rTensor_tmul _ _ _ _).symm) f
  rw [mixedCochainRestriction_externalTensorCochain] at hd
  rw [mixedCochainRestriction_externalTensorCochain]
  exact hd.trans (by simpa only [AlternatingMap.compLinearMap_id] using hn.symm)

private theorem exterior_ιMulti_comp_finCongr {W : Type*} [AddCommGroup W] [Module ℂ W]
    {a c : ℕ} (h : a = c) (v : Fin c → W) :
    (exteriorPower.ιMulti ℂ a (v ∘ finCongr h) : ExteriorAlgebra ℂ W) =
      exteriorPower.ιMulti ℂ c v := by
  subst c
  rfl

/-- Interchanging the two blocks in a tuple contributes the Koszul sign
for the two block sizes. -/
theorem cochain_append_swap {W Y : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Y] [Module ℂ Y] {n a c : ℕ}
    (h : n = a + c) (f : Cochain W Y n) (x : Fin a → W) (y : Fin c → W) :
    f (Fin.append y x ∘ finCongr (h.trans (Nat.add_comm a c))) =
      (-1 : ℂ) ^ (a*c) • f (Fin.append x y ∘ finCongr h) := by
  have hE :
      exteriorPower.ιMulti ℂ n (Fin.append y x ∘ finCongr (h.trans (Nat.add_comm a c))) =
        (-1 : ℂ) ^ (a*c) • exteriorPower.ιMulti ℂ n (Fin.append x y ∘ finCongr h) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, exterior_ιMulti_comp_finCongr, exterior_ιMulti_comp_finCongr,
      ← wedgeProduct_ιMulti, ← wedgeProduct_ιMulti]
    simpa only [wedgeProduct_coe, Nat.mul_comm c a] using
      exteriorAlgebra_mul_swap (exteriorPower.ιMulti ℂ c y) (exteriorPower.ιMulti ℂ a x)
  have he := congrArg (exteriorPower.alternatingMapLinearEquiv f) hE
  simpa only [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using he

/-- The exterior product vanishes on separated tuples outside its own bidegree. -/
theorem externalTensorCochain_apply_off_bidegree {b d : ℕ} (a c : ℕ)
    (h : a + c = b + d) (hne : a ≠ b)
    (f : Cochain N V a) (g : Cochain T D c) (x : Fin b → N) (y : Fin d → T) :
    externalTensorCochain a c f g
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h) = 0 :=
  mixedCochainExtension_apply_off_bidegree (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T)
    a c h hne (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) (fun _ ↦ rfl) (fun _ ↦ rfl)
    _ x y

/-- The exterior product commutes with simultaneous changes of
arguments and coefficients in the two factors. -/
theorem externalTensorCochain_natural
    {N' T' V' D' : Type*} [AddCommGroup N'] [Module ℂ N']
    [AddCommGroup T'] [Module ℂ T'] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup D'] [Module ℂ D']
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c)
    (l : N' →ₗ[ℂ] N) (r : T' →ₗ[ℂ] T)
    (u : V →ₗ[ℂ] V') (v : D →ₗ[ℂ] D') :
    (TensorProduct.map u v).compAlternatingMap
      ((externalTensorCochain a c f g).compLinearMap (l.prodMap r)) =
      externalTensorCochain a c
        (u.compAlternatingMap (f.compLinearMap l))
        (v.compAlternatingMap (g.compLinearMap r)) := by
  apply productCochain_ext_of_blocks
  intro b d h x y
  have hargs : (l.prodMap r) ∘
        (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h.symm) =
      Fin.append (fun i ↦ (l (x i), 0)) (fun j ↦ (0, r (y j))) ∘ finCongr h.symm := by
    have he (k : Fin (b + d)) :
        (l.prodMap r) (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) k) =
        Fin.append (fun i ↦ (l (x i), 0)) (fun j ↦ (0, r (y j))) k := by
      refine Fin.addCases ?_ ?_ k
      · intro i
        simp [LinearMap.prodMap_apply]
      · intro j
        simp [LinearMap.prodMap_apply]
    exact funext fun k ↦ he (finCongr h.symm k)
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply]
  have hargs' :
      (fun i ↦ (l.prodMap r) (((Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j))) ∘ finCongr h.symm) i)) =
        Fin.append (fun i ↦ (l (x i), 0)) (fun j ↦ (0, r (y j))) ∘ finCongr h.symm := hargs
  rw [hargs']
  by_cases hb : b = a
  · subst b
    have hd : d = c := by omega
    subst d
    have hfin : finCongr h.symm = Equiv.refl (Fin (a+c)) := Equiv.ext fun _ ↦ Fin.ext rfl
    rw [hfin]
    change (TensorProduct.map u v) (externalTensorCochain a c f g
      (Fin.append (fun i ↦ (l (x i), 0)) (fun j ↦ (0, r (y j))))) =
      externalTensorCochain a c (u.compAlternatingMap (f.compLinearMap l))
        (v.compAlternatingMap (g.compLinearMap r)) (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)))
    rw [externalTensorCochain_apply_append, externalTensorCochain_apply_append,
      TensorProduct.map_tmul]
    rfl
  · rw [externalTensorCochain_apply_off_bidegree a c h.symm (Ne.symm hb),
      externalTensorCochain_apply_off_bidegree a c h.symm (Ne.symm hb), map_zero]


/-- Transport a product cochain by exchanging the domain and coefficient factors. -/
def swapProductCochain {m n : ℕ} (h : m = n)
    (f : Cochain (N × T) (V ⊗[ℂ] D) m) : Cochain (T × N) (D ⊗[ℂ] V) n :=
  (TensorProduct.comm ℂ V D).toLinearMap.compAlternatingMap
    ((f.compLinearMap (LinearEquiv.prodComm ℂ T N).toLinearMap).domDomCongr (finCongr h))

theorem swapProductCochain_apply_blocks {m n b d : ℕ} (h : m = n) (hbd : n = b + d)
    (f : Cochain (N × T) (V ⊗[ℂ] D) m) (x : Fin b → T) (y : Fin d → N) :
    swapProductCochain h f
        (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd) =
      TensorProduct.comm ℂ V D
        (f (Fin.append (fun i ↦ (0, x i)) (fun j ↦ (y j, 0)) ∘ finCongr (h.trans hbd))) := by
  let s := (LinearEquiv.prodComm ℂ T N).toLinearMap
  change TensorProduct.comm ℂ V D
    (f (s ∘ ((Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd)
      ∘ finCongr h))) = _
  apply congrArg (fun v ↦ TensorProduct.comm ℂ V D (f v))
  funext k
  have hk : finCongr hbd (finCongr h k) = finCongr (h.trans hbd) k := Fin.ext rfl
  change s (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j))
    (finCongr hbd (finCongr h k))) = _
  rw [hk]
  change s (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) (finCongr (h.trans hbd) k)) =
    Fin.append (fun i ↦ (0, x i)) (fun j ↦ (y j, 0)) (finCongr (h.trans hbd) k)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (finCongr (h.trans hbd) k)
  · simp [s]
  · simp [s]

/-- Exchanging the two factors of the exterior product contributes the Koszul sign. -/
theorem externalTensorCochain_swap (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c) :
    swapProductCochain (Nat.add_comm a c) (externalTensorCochain a c f g) =
      (-1 : ℂ) ^ (a*c) • externalTensorCochain c a g f := by
  apply productCochain_ext_of_blocks
  intro b d hbd x y
  rw [swapProductCochain_apply_blocks]
  change _ = (-1 : ℂ) ^ (a*c) • externalTensorCochain c a g f _
  by_cases hb : b = c
  · subst b
    have hd : d = a := by omega
    subst d
    have hswap := cochain_append_swap (rfl : a + c = a + c)
      (externalTensorCochain a c f g) (fun j ↦ (y j, 0)) (fun i ↦ (0, x i))
    rw [hswap]
    change TensorProduct.comm ℂ V D
      ((-1 : ℂ) ^ (a*c) • externalTensorCochain a c f g
        (Fin.append (fun j ↦ (y j, 0)) (fun i ↦ (0, x i)))) =
      (-1 : ℂ) ^ (a*c) • externalTensorCochain c a g f
        (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)))
    rw [map_smul, externalTensorCochain_apply_append, externalTensorCochain_apply_append,
      TensorProduct.comm_tmul]
  · let h₀ : a + c = d + b := (Nat.add_comm a c).trans (hbd.symm.trans (Nat.add_comm b d))
    have hd : a ≠ d := by omega
    have hswap := cochain_append_swap h₀ (externalTensorCochain a c f g)
      (fun j ↦ (y j, 0)) (fun i ↦ (0, x i))
    rw [hswap, externalTensorCochain_apply_off_bidegree a c h₀ hd f g y x,
      externalTensorCochain_apply_off_bidegree c a hbd.symm (Ne.symm hb) g f x y,
      smul_zero, map_zero, smul_zero]


/-- Exchanging the two factors commutes with the Chevalley–Eilenberg differential. -/
theorem differential_swapProductCochain {m n : ℕ} (h : m = n)
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (f : Cochain (N × T) (V ⊗[ℂ] D) m) :
    swapProductCochain (congrArg Nat.succ h)
      (differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂) m f) =
    differential (productCochainCoefficientAction ρ₂ ρ₁) (productCochainBracket b₂ b₁) n
      (swapProductCochain h f) := by
  subst n
  let r := (LinearEquiv.prodComm ℂ T N).toLinearMap
  let C := (TensorProduct.comm ℂ V D).toLinearMap
  have hb (x y : T × N) :
      r (productCochainBracket b₂ b₁ x y) = productCochainBracket b₁ b₂ (r x) (r y) := by
    simp [r, productCochainBracket_apply]
  have ha (x : T × N) (w : V ⊗[ℂ] D) :
      C (productCochainCoefficientAction ρ₁ ρ₂ (r x) w) =
        productCochainCoefficientAction ρ₂ ρ₁ x (C w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul v d =>
      simp [C, r, productCochainCoefficientAction, LinearMap.rTensorHom, LinearMap.lTensorHom,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, add_comm]
  exact differential_natural (productCochainCoefficientAction ρ₂ ρ₁) (productCochainBracket b₂ b₁)
    (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
    (productCochainBracket_skew b₂ b₁ h₂ h₁)
    (productCochainBracket_skew b₁ b₂ h₁ h₂)
    r C hb ha f

theorem externalTensorCochain_differential_left_apply
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c)
    (x : Fin (a+1) → N) (y : Fin c → T) :
    differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
      (a+c) (externalTensorCochain a c f g)
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘
        finCongr (Nat.add_right_comm a 1 c).symm) =
    differential ρ₁ b₁ a f x ⊗ₜ[ℂ] g y := by
  have h := externalTensorCochain_differential_left ρ₁ ρ₂ b₁ b₂ h₁ h₂ a c f g
  have he := congrArg (fun F : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V ⊗[ℂ] D) (a+1) ↦
    F x (exteriorPower.ιMulti ℂ c y)) h
  rw [mixedCochainRestriction_apply, mixedCochainRestriction_apply] at he
  simp only [Function.comp_def, LinearMap.inl_apply, LinearMap.inr_apply] at he
  rw [externalTensorCochain_apply_append] at he
  exact he

private theorem koszul_square (n : ℕ) :
    (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem koszul_adjacent (a c : ℕ) :
    (-1 : ℂ)^(a*(c+1)) * (-1 : ℂ)^(a*c) = (-1 : ℂ)^a := by
  rw [Nat.mul_add, Nat.mul_one, pow_add, mul_right_comm, koszul_square, one_mul]

/-- The component of the product differential in bidegree \((a,c+1)\)
is the differential of the second cochain with sign \((-1)^a\). -/
theorem externalTensorCochain_differential_right_apply
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c)
    (x : Fin a → N) (y : Fin (c+1) → T) :
    differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
      (a+c) (externalTensorCochain a c f g)
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr (Nat.add_assoc a c 1)) =
    (-1 : ℂ)^a • (f x ⊗ₜ[ℂ] differential ρ₂ b₂ c g y) := by
  let G := externalTensorCochain a c f g
  let dG := differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
    (a+c) G
  let hs := Nat.add_comm a c
  let h₀ := Nat.add_assoc a c 1
  let h' := (Nat.add_right_comm c 1 a).symm
  let z := Fin.append (fun i ↦ (y i, 0)) (fun j ↦ (0, x j)) ∘ finCongr h'
  have h := differential_swapProductCochain hs ρ₁ ρ₂ b₁ b₂ h₁ h₂ G
  have he := congrArg (fun F : Cochain (T × N) (D ⊗[ℂ] V) (c+a+1) ↦ F z) h
  have hG : swapProductCochain hs G = (-1 : ℂ)^(a*c) • externalTensorCochain c a g f :=
    externalTensorCochain_swap a c f g
  rw [hG, map_smul, AlternatingMap.smul_apply] at he
  change swapProductCochain (congrArg Nat.succ hs) dG z = _ at he
  dsimp only [z] at he
  rw [swapProductCochain_apply_blocks, externalTensorCochain_differential_left_apply ρ₂ ρ₁ b₂ b₁ h₂ h₁]
    at he
  rw [cochain_append_swap h₀ dG (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)), map_smul] at he
  apply (TensorProduct.comm ℂ V D).injective
  have he' := congrArg (fun w : D ⊗[ℂ] V ↦ (-1 : ℂ)^(a*(c+1)) • w) he
  simpa only [smul_smul, koszul_square, one_smul, koszul_adjacent, map_smul, TensorProduct.comm_tmul]
    using he'


private theorem externalTensorCochain_differential_zero_right_short
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c)
    {b d : ℕ} (h : a+c+1 = b+d) (hd : d < c) (x : Fin b → N) (y : Fin d → T) :
    differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
      (a+c) (externalTensorCochain a c f g)
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h) = 0 := by
  let i := LinearMap.inl ℂ N T
  let L := i.range
  have hL {u v : N × T} (hu : u ∈ L) (hv : v ∈ L) :
      productCochainBracket b₁ b₂ u v ∈ L := by
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨b₁ u v, by simp [i, productCochainBracket_apply]⟩
  have hf : externalTensorCochain a c f g ∈ transverseCochainFiltration L (a+c) c := by
    apply mixedCochainExtension_mem_filtration
    rintro _ ⟨u, rfl⟩
    rfl
  have hz := differential_mem_transverseCochainFiltration L
    (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
    (productCochainBracket_skew b₁ b₂ h₁ h₂) hL hf
  apply hz
  rw [outsideCount_comp_equiv]
  exact (outsideCount_append_le_right L (fun k ↦ (x k, 0)) (fun j ↦ (0, y j))
    (fun k ↦ ⟨x k, rfl⟩)).trans_lt hd

private theorem externalTensorCochain_differential_zero_left_short
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c)
    {b d : ℕ} (h : a+c+1 = b+d) (hb : b < a) (x : Fin b → N) (y : Fin d → T) :
    differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
      (a+c) (externalTensorCochain a c f g)
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h) = 0 := by
  let hs := Nat.add_comm a c
  let h' : c+a+1 = d+b := (congrArg Nat.succ hs.symm).trans (h.trans (Nat.add_comm b d))
  let z := Fin.append (fun i ↦ (y i, 0)) (fun j ↦ (0, x j)) ∘ finCongr h'
  let F := externalTensorCochain a c f g
  let dF := differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂) (a+c) F
  have he := congrArg (fun u : Cochain (T × N) (D ⊗[ℂ] V) (c+a+1) ↦ u z)
    (differential_swapProductCochain hs ρ₁ ρ₂ b₁ b₂ h₁ h₂ F)
  have hF : swapProductCochain hs F = (-1 : ℂ)^(a*c) • externalTensorCochain c a g f :=
    externalTensorCochain_swap a c f g
  rw [hF, map_smul, AlternatingMap.smul_apply] at he
  change swapProductCochain (congrArg Nat.succ hs) dF z = _ at he
  dsimp only [z] at he
  rw [swapProductCochain_apply_blocks,
    externalTensorCochain_differential_zero_right_short ρ₂ ρ₁ b₂ b₁ h₂ h₁ c a g f h' hb y x,
    smul_zero] at he
  rw [cochain_append_swap h dF (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)), map_smul] at he
  apply (TensorProduct.comm ℂ V D).injective
  have he' := congrArg (fun w : D ⊗[ℂ] V ↦ (-1 : ℂ)^(b*d) • w) he
  simpa only [smul_smul, koszul_square, one_smul, smul_zero, map_zero] using he'

private theorem reindex_externalTensorCochain_blocks {a c n b d : ℕ}
    (h : a+c = n) (e : n = b+d)
    (f : Cochain N V a) (g : Cochain T D c) (x : Fin b → N) (y : Fin d → T) :
    ((externalTensorCochain a c f g).domDomCongr (finCongr h))
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr e) =
    externalTensorCochain a c f g
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr (h.trans e)) := by
  apply congrArg (externalTensorCochain a c f g)
  funext k
  exact congrArg (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j))) (Fin.ext rfl)

/-- The product cochain differential is the total tensor differential. -/
theorem externalTensorCochain_differential
    (ρ₁ : N →ₗ[ℂ] Module.End ℂ V) (ρ₂ : T →ₗ[ℂ] Module.End ℂ D)
    (b₁ : N →ₗ[ℂ] N →ₗ[ℂ] N) (b₂ : T →ₗ[ℂ] T →ₗ[ℂ] T)
    (h₁ : ∀ x y, b₁ y x = -b₁ x y) (h₂ : ∀ x y, b₂ y x = -b₂ x y)
    (a c : ℕ) (f : Cochain N V a) (g : Cochain T D c) :
    differential (productCochainCoefficientAction ρ₁ ρ₂) (productCochainBracket b₁ b₂)
        (a+c) (externalTensorCochain a c f g) =
      (externalTensorCochain (a+1) c (differential ρ₁ b₁ a f) g).domDomCongr
          (finCongr (Nat.add_right_comm a 1 c)) +
        (-1 : ℂ)^a • (externalTensorCochain a (c+1) f (differential ρ₂ b₂ c g)).domDomCongr
          (finCongr (Nat.add_assoc a c 1).symm) := by
  apply productCochain_ext_of_blocks
  intro b d hbd x y
  simp only [AlternatingMap.add_apply, AlternatingMap.smul_apply, reindex_externalTensorCochain_blocks]
  by_cases hb : b = a+1
  · subst b
    have hd : d = c := by omega
    subst d
    rw [externalTensorCochain_differential_left_apply ρ₁ ρ₂ b₁ b₂ h₁ h₂,
      externalTensorCochain_apply_off_bidegree a (c+1) _ (Nat.ne_of_lt (Nat.lt_succ_self a)), smul_zero, add_zero]
    exact (externalTensorCochain_apply_append (a+1) c (differential ρ₁ b₁ a f) g x y).symm
  · by_cases ha : b = a
    · subst b
      have hd : d = c+1 := by omega
      subst d
      rw [externalTensorCochain_differential_right_apply ρ₁ ρ₂ b₁ b₂ h₁ h₂,
        externalTensorCochain_apply_off_bidegree (a+1) c _ (Nat.succ_ne_self a), zero_add]
      exact congrArg (fun v ↦ (-1 : ℂ)^a • v)
        (externalTensorCochain_apply_append a (c+1) f (differential ρ₂ b₂ c g) x y).symm
    · rw [externalTensorCochain_apply_off_bidegree (a+1) c _ (Ne.symm hb),
        externalTensorCochain_apply_off_bidegree a (c+1) _ (Ne.symm ha), smul_zero, add_zero]
      have hl : d < c ∨ b < a := by omega
      rcases hl with hr | hl
      · exact externalTensorCochain_differential_zero_right_short ρ₁ ρ₂ b₁ b₂ h₁ h₂ a c f g
          hbd.symm hr x y
      · exact externalTensorCochain_differential_zero_left_short ρ₁ ρ₂ b₁ b₂ h₁ h₂ a c f g
          hbd.symm hl x y


end ClassicalFPP.LieCochain
