import AlgebraicFPP.CentralEvenCoordinates
import AlgebraicFPP.EvenPointKernel
import AlgebraicFPP.RealCentralInvolution
import AlgebraicFPP.RotationQuotient

/-! Construction of the compact quotient by a nonidentity central involution. -/
noncomputable section
open WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix
open ABPTV RationalComodule Rotation


/-- The compact map to the orthogonal quotient. The pullback is injective,
its differential is an isomorphism and the kernel consists of the two indicated points.
The Cartan pair, the defining action and the compact weights will descend along this map. -/
def HasRotationQuotient {B : Type} [CommRing B] [HopfAlgebra ℝ B]
    (z : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A))
    (p : Inflation A B),
    toConv (z.comp p.pullℂ.toAlgHom) = 1 ∧
    ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv z


variable {B : Type} [CommRing B] [HopfAlgebra ℝ B]
local notation "G" => WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)

private theorem complex_injective : Function.Injective (complexPointHom B) := by
  intro p q h
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  apply Complex.ofReal_injective
  have ha := congrArg (fun ε : G ↦ ε ((1 : ℂ) ⊗ₜ[ℝ] a)) h
  simpa only [complexPointHom_apply,complexPoint_tmul,one_mul] using ha

private theorem complex_even {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (r : WithConv (B →ₐ[ℝ] ℝ)) (h : Function.Involutive (shift r))
    (i : A →ₐc[ℝ] B) (hi : ∀ b, shift r b = b → ∃ a, i a = b) :
    ∃ σ : (ℂ ⊗[ℝ] B) →ₐ[ℂ] (ℂ ⊗[ℝ] B), Function.Involutive σ ∧
      (∀ x, σ x = x → ∃ a, Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i a = x) ∧
      ∀ x, Coalgebra.counit (R := ℂ) (σ x) = complexPoint B r.ofConv x := by
  let j := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
  let σ : (ℂ ⊗[ℝ] B) →ₐ[ℂ] (ℂ ⊗[ℝ] B) := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (shift r)
  refine ⟨σ,?_,?_,?_⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul c b => simp [σ,h b]
  · have he (x : ℂ ⊗[ℝ] B) : ∃ a, j a = x + σ x := by
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0,by simp⟩
      | add x y hx hy =>
        obtain ⟨a,ha⟩ := hx
        obtain ⟨b,hb⟩ := hy
        exact ⟨a+b,by rw [map_add,ha,hb,map_add σ]; abel⟩
      | tmul c b =>
        obtain ⟨a,ha⟩ := hi (b + shift r b) (by rw [map_add,h b,add_comm])
        exact ⟨c ⊗ₜ[ℝ] a,by simp [j,σ,ha,TensorProduct.tmul_add]⟩
    intro x hx
    obtain ⟨a,ha⟩ := he x
    refine ⟨(2:ℂ)⁻¹ • a, ?_⟩
    change j _ = _
    rw [map_smul,ha,hx,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul c b =>
      have hb := shift_eval r 1 b
      rw [mul_one,AlgHom.convOne_apply] at hb
      change Coalgebra.counit (R := ℝ) (shift r b) = r.ofConv b at hb
      simp [σ,TensorProduct.counit_tmul,Algebra.smul_def,hb,mul_comm]

/-- A central involution on the complexification of a connected compact group
gives a real quotient with the same Lie algebra and the prescribed kernel. -/
theorem rotation_quotient [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)] (K : CompactRealization B)
    (hc : ∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1)
    (z : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (hne : z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] B))
    (hz : toConv z * toConv z = 1) (hcentral : ∀ q : G, toConv z * q = q * toConv z) :
    HasRotationQuotient z := by
  obtain ⟨p,hp⟩ := K.real_central_involution (toConv z) hz hcentral
  change z = complexPoint B p at hp
  subst z
  let r := toConv p
  have hrr : r*r = 1 := by
    apply complex_injective
    rw [map_mul,map_one]
    exact hz
  have hrc (k) : r*k = k*r := by
    apply complex_injective
    rw [map_mul,map_mul]
    exact hcentral _
  have hs : ∀ a b : B, (∀ k : WithConv (B →ₐ[ℝ] ℝ), k.ofConv a = k.ofConv b) → a = b := by
    intro a b he
    exact (complexPointFamily_separating_iff (fun k : K.K ↦ (K.point k).ofConv)).mp
      K.separating a b (fun k ↦ he (K.point k))
  have hr : Function.Involutive (shift r) := by
    intro b
    apply hs
    intro k
    rw [shift_eval,shift_eval,← mul_assoc,hrr,one_mul]
  let : Algebra.FiniteType ℝ B := Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat ℂ
  obtain ⟨A,_,_,_,i,hi,h₁,h₂⟩ := even_coordinates r hr hrc hs
  obtain ⟨σ,hσ,hfix,he⟩ := complex_even r hr i h₂
  let j := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
  have hj : Function.Injective j := complexifiedCoordinate_injective i hi
  have ha : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := by
    intro a b hab
    apply hj
    apply K.algebraicPoints
    exact fun k ↦ hab (k.comp j.toAlgHom)
  have hconn : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1 := by
    intro x hx
    rcases hc (j x) (by rw [← map_mul,hx]) with h|h
    · exact .inl (hj (h.trans (map_zero _).symm))
    · exact .inr (hj (h.trans (map_one _).symm))
  let e := LieEquiv.ofBijective (coordinateTangentMap j)
    ⟨tangent_kernel j σ _ hσ hfix he hne,
      coordinateTangentMap_surjective j hj ha hconn K.algebraicPoints hc⟩
  let π : Inflation A B := ⟨i,hi,e,fun T ↦ (coordinateTangentMap_functional j T).symm⟩
  refine ⟨A,_,_,inferInstance,π,?_,?_⟩
  · apply WithConv.ext
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    change complexPoint B r.ofConv (j (1 ⊗ₜ[ℝ] a)) =
      (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (1 ⊗ₜ[ℝ] a)
    simp [j,AlgHom.convOne_apply,TensorProduct.counit_tmul,Algebra.smul_def,h₁]
  · intro k hk
    have hv (a) : k.ofConv (j a) = Coalgebra.counit (R := ℂ) (j a) := by
      rw [CoalgHomClass.counit_comp_apply]
      exact DFunLike.congr_fun (congrArg WithConv.ofConv hk) a
    exact (point_kernel j σ _ hσ hfix he k.ofConv hv).imp
      (fun h ↦ WithConv.ext h) (fun h ↦ WithConv.ext h)

end ClassicalFPP.SectionSix
