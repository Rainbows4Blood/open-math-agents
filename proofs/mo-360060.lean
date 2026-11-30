import OMAStatements.S_mo_360060
import Mathlib

/-!
# Two counterexamples to transfinite divisibility implications

Source: https://mathoverflow.net/questions/360060
Credit: @Rainbows4Blood

For Question 2 use the rational algebra with two radical generators and all
products of generators zero. On the double of a vector space let the two
generators send (v,w) to (0,v) and (0,Tv). Parent shifts on ordinal trees
give a proper class of distinguished points: a map preserving the roots
forces the source ordinal to be at most the target ordinal. Every scalar
is a unit or has square zero, so all scalar ranks are at most two.

For Question 1 take endomorphisms of k[X] that, modulo finite-rank maps,
are fractions of polynomial multiplication operators. Multiplication by X
has a left inverse but no right inverse, giving an infinite descending
chain on the regular right module. Every operator has finite-dimensional
range or cokernel, and the ring has inner inverses. These facts allow a
compatible preimage in the intersection of all finite stages for every
right module. All scalar ranks are therefore bounded by omega.
-/

namespace RankTree
open Ordinal
universe u
noncomputable section

abbrev K := ULift.{u} ℚ

abbrev Node (o : Ordinal.{u}) := List o.ToType
abbrev V (o : Ordinal.{u}) := Node o →₀ K.{u}

def level (o : Ordinal.{u}) : Node o → Ordinal.{u}
  | [] => o
  | i::_ => i.toOrd.val

theorem level_le (o : Ordinal.{u}) (l : Node o) : level o l ≤ o := by
  cases l with
  | nil => rfl
  | cons i l => exact i.toOrd.property.le

def basis (o : Ordinal.{u}) (l : Node o) : V o := Finsupp.single l 1

def parent (o : Ordinal.{u}) : Node o → V o
  | [] => 0
  | i::l => if i.toOrd.val < level o l then basis o l else 0

def shift (o : Ordinal.{u}) : V o →ₗ[K.{u}] V o := Finsupp.linearCombination K.{u} (parent o)

theorem shift_basis (o : Ordinal.{u}) (l : Node o) : shift o (basis o l)=parent o l := by
  simp [shift,basis,Finsupp.linearCombination_single]

theorem child {o : Ordinal.{u}} (l : Node o) {γ : Ordinal.{u}} (h : γ<level o l) :
    ∃ k : Node o, level o k=γ ∧ shift o (basis o k)=basis o l := by
  let i : o.ToType := Ordinal.ToType.mk ⟨γ,h.trans_le (level_le _ _)⟩
  have hi : i.toOrd.val=γ := by simp [i,Ordinal.ToType.toOrd]
  exact ⟨i::l,hi,by rw [shift_basis]; simp [parent,hi,h]⟩

theorem coefficient_zero (o : Ordinal.{u}) (t : Node o) (v : V o)
    (hv : ∀ l, level o l < level o t → v l=0) : shift o v t=0 := by
  classical
  change (∑ l ∈ v.support, v l • parent o l) t=0
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro l hl
  cases l with
  | nil => simp [parent]
  | cons i l =>
    by_cases hi : i.toOrd.val < level o l
    · by_cases hl' : l=t
      · subst l
        rw [hv (i::t) hi,zero_smul,Finsupp.zero_apply]
      · simp [parent,hi,basis,Finsupp.single_eq_of_ne (Ne.symm hl')]
    · simp [parent,hi]

/-- A function that commutes with the shifts and sends root to root can only
go from the shorter ordinal tree to the longer one. -/
theorem le_of_root_map {a b : Ordinal.{u}} (f : V a → V b)
    (comm : ∀ v, f (shift a v)=shift b (f v)) (root : f (basis a [])=basis b []) : a≤b := by
  have vanish (γ : Ordinal.{u}) (t : Node b) (ht : level b t=γ) (l : Node a) (hl : γ<level a l) :
      f (basis a l) t=0 := by
    induction γ using WellFoundedLT.induction generalizing l t with
    | ind γ ih =>
      obtain ⟨k,hk,hs⟩ := child l hl
      rw [←hs,comm]
      apply coefficient_zero
      intro u hu
      rw [ht] at hu
      exact ih (level b u) hu u rfl k (hu.trans_eq hk.symm)
  by_contra! hl
  have h := vanish b [] rfl [] hl
  rw [root] at h
  simp [basis] at h
end
end RankTree

namespace RankExample
open RankTree OMA.S_mo_360060
universe u
noncomputable section

abbrev R := TrivSqZeroExt K.{u} (K.{u} × K.{u})
abbrev W (a : Ordinal.{u}) := V a × V a

def act (a : Ordinal.{u}) (s : R.{u}ᵐᵒᵖ) (x : W a) : W a :=
  (s.unop.fst • x.1,
   s.unop.fst • x.2 + s.unop.snd.1 • x.1 + s.unop.snd.2 • shift a x.1)

local instance rep (a : Ordinal.{u}) : Module R.{u}ᵐᵒᵖ (W a) where
  smul := act a
  one_smul := by intro x; change act a 1 x=x; apply Prod.ext <;> simp [act]
  zero_smul := by intro x; change act a 0 x=0; apply Prod.ext <;> simp [act]
  smul_zero := by intro s; change act a s 0=0; apply Prod.ext <;> simp [act]
  smul_add := by
    intro s x y
    change act a s (x+y)=act a s x+act a s y
    apply Prod.ext <;> simp [act,smul_add]
    abel
  add_smul := by
    intro s t x
    change act a (s+t) x=act a s x+act a t x
    apply Prod.ext <;> simp [act,add_smul]
    abel
  mul_smul := by
    intro s t x
    change act a (s*t) x=act a s (act a t x)
    apply Prod.ext
    · simp [act,smul_smul,mul_comm]
    · simp [act,smul_add,add_smul,smul_smul]
      module

abbrev treeModule (a : Ordinal.{u}) : ModuleCat.{u} R.{u}ᵐᵒᵖ := ModuleCat.of _ (W a)
def root (a : Ordinal.{u}) : treeModule a := ((0,basis a []) : W a)

private def eps : R.{u}ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inr (1,0))
private def delta : R.{u}ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inr (0,1))

private theorem eps_act (a : Ordinal.{u}) (x : W a) :
    (eps.{u} • x : W a)=(0,x.1) := by change act a eps.{u} x=_; simp [eps,act]

private theorem delta_act (a : Ordinal.{u}) (x : W a) :
    (delta.{u} • x : W a)=(0,shift a x.1) := by change act a delta.{u} x=_; simp [delta,act]

theorem ordered {a b : Ordinal.{u}} (F : treeModule a →ₗ[R.{u}ᵐᵒᵖ] treeModule b)
    (hr : F (root a)=root b) : a≤b := by
  let f (v : V a) : V b := (F (show treeModule a from ((0,v) : W a)) : W b).2
  have row (x : W a) : f x.1=(F x : W b).1 := by
    have he := F.map_smul eps.{u} (x : treeModule a)
    change F (eps.{u} • x : W a) = (eps.{u} • (F x : W b) : W b) at he
    rw [eps_act,eps_act] at he
    exact congrArg Prod.snd he
  apply le_of_root_map f _ (congrArg Prod.snd hr)
  intro v
  let x : W a := (v,0)
  have he := F.map_smul delta.{u} (x : treeModule a)
  change F (delta.{u} • x : W a) = (delta.{u} • (F x : W b) : W b) at he
  rw [delta_act,delta_act] at he
  exact (congrArg Prod.snd he).trans (congrArg (shift b) (row x).symm)

end
end RankExample

namespace RankExample
open OMA.S_mo_360060
universe u
noncomputable section

private theorem weak_sym {R : Type u} [Ring R] {M N : ModuleCat Rᵐᵒᵖ} {x : M} {y : N}
    (h : weaklyEquivalent M N x y) : weaklyEquivalent N M y x := ⟨h.2,h.1⟩

private theorem weak_trans {R : Type u} [Ring R] {M N P : ModuleCat Rᵐᵒᵖ} {x : M} {y : N} {z : P}
    (h : weaklyEquivalent M N x y) (k : weaklyEquivalent N P y z) : weaklyEquivalent M P x z := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := k
  exact ⟨⟨u.comp f,by simp [hf,hu]⟩,⟨g.comp v,by simp [hv,hg]⟩⟩

theorem many_classes : properClassOfPointedModules R.{u} := by
  intro I M x
  by_contra! h
  have represent (a : Ordinal.{u}) : ∃ i : I, weaklyEquivalent (M i) (treeModule a) (x i) (root a) :=
    h (treeModule a) (root a)
  choose idx cert using represent
  have inj : Function.Injective idx := by
    intro a b hab
    have hb : weaklyEquivalent (M (idx a)) (treeModule b) (x (idx a)) (root b) := hab ▸ cert b
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := weak_trans (weak_sym (cert a)) hb
    exact le_antisymm (ordered f hf) (ordered g hg)
  exact not_injective_of_ordinal idx inj

private theorem at_nat {S : Type u} [Ring S] (s : S) (M : ModuleCat.{u} Sᵐᵒᵖ) (n : ℕ) :
    stage s M (n:Ordinal.{u}) = Set.range (fun x : M => MulOpposite.op (s^n) • x) := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    rw [Nat.cast_succ]
    conv_lhs => rw [stage,Ordinal.limitRecOn_add_one]
    change ((fun x : M => MulOpposite.op s • x) '' stage s M (n:Ordinal)) = _
    rw [ih,← Set.range_comp]
    congr 1
    funext x
    simp [pow_succ,mul_smul]

theorem bounded : ¬ unboundedRanks R.{u} := by
  rintro ⟨s,hs⟩
  by_cases h0 : s.fst=0
  · have hpow : s^2=0 := by
      apply TrivSqZeroExt.ext <;> simp [pow_two,h0]
    obtain ⟨M,hm⟩ := hs 2
    apply hm
    change stage s M ((2:ℕ):Ordinal) = stage s M ((3:ℕ):Ordinal)
    rw [at_nat,at_nat,show s^3=s^2*s by ring,hpow,zero_mul]
  · have hu : IsUnit s := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h0)
    obtain ⟨M,hm⟩ := hs 0
    apply hm
    change stage s M ((0:ℕ):Ordinal) = stage s M ((1:ℕ):Ordinal)
    rw [at_nat,at_nat]
    simp only [pow_zero,MulOpposite.op_one,one_smul,pow_one,Set.range_id']
    exact (Set.range_eq_univ.mpr (hu.op.smul_bijective (β:=M)).surjective).symm

theorem counterexample :
    properClassOfPointedModules R.{u} ∧ ¬unboundedRanks R.{u} := ⟨many_classes,bounded⟩

end
end RankExample

namespace OmegaCriterion
open OMA.S_mo_360060 Ordinal
universe u
variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]

def right (x : M) (s : R) : M := MulOpposite.op s • x

private theorem right_mul (x : M) (s t : R) : right x (s*t)=right (right x s) t := by
  simp [right,mul_smul]

def lifts (s : R) (n : ℕ) (x : M) : Prop := ∃ z : M, right z (s^n)=x

private theorem shorter {s : R} {i j : ℕ} {x : M} (h : i≤j) (v : lifts s j x) : lifts s i x := by
  obtain ⟨z,hz⟩ := v
  refine ⟨right z (s^(j-i)),?_⟩
  rw [←right_mul,←pow_add,Nat.sub_add_cancel h,hz]

private theorem lift_sub {s : R} {n : ℕ} {x y : M} (hx : lifts s n x) (hy : lifts s n y) :
    lifts s n (x-y) := by
  obtain ⟨v,rfl⟩ := hx; obtain ⟨w,rfl⟩ := hy
  exact ⟨v-w,by simp [right,smul_sub]⟩

private theorem lift_add {s : R} {n : ℕ} {x y : M} (hx : lifts s n x) (hy : lifts s n y) :
    lifts s n (x+y) := by
  obtain ⟨v,rfl⟩ := hx; obtain ⟨w,rfl⟩ := hy
  exact ⟨v+w,by simp [right,smul_add]⟩

private theorem in_kernel {s t : R} {N : ℕ}
    (hc : ∀ n : ℕ, ∃ r : R, (1-s^(N+1)*t)*s^N=r*s^n)
    {x : M} (hx : lifts s N x) (hz : right x s=0) : ∀ n, lifts s n x := by
  obtain ⟨v,rfl⟩ := hx
  have hzero : right v (s^(N+1))=0 := by rwa [pow_succ,right_mul]
  have hid : right v (1-s^(N+1)*t)=v := by
    unfold right at *
    simp only [MulOpposite.op_pow] at hzero
    simp [sub_smul,mul_smul,hzero]
  intro n
  obtain ⟨r,hr⟩ := hc n
  exact ⟨right v r,by rw [←right_mul,←hr,right_mul,hid]⟩

/-- A kernel element divisible to depth N is divisible to all depths. This lets a
single preimage serve at every finite stage. -/
theorem coherent_preimage {s t : R} {N : ℕ}
    (hc : ∀ n : ℕ, ∃ r : R, (1-s^(N+1)*t)*s^N=r*s^n)
    {x : M} (hx : ∀ n, lifts s n x) : ∃ y, (∀ n, lifts s n y) ∧ right y s=x := by
  have pre (j : ℕ) : ∃ y : M, lifts s j y ∧ right y s=x := by
    obtain ⟨v,hv⟩ := hx (j+1)
    exact ⟨right v (s^j),⟨v,rfl⟩,by rwa [←right_mul,←pow_succ]⟩
  obtain ⟨y,hy,he⟩ := pre N
  refine ⟨y,?_,he⟩
  intro n
  by_cases hn : n≤N
  · exact shorter hn hy
  · obtain ⟨z,hz,hez⟩ := pre n
    have hv := lift_sub hy (shorter (by omega : N≤n) hz)
    have hk : right (y-z) s=0 := by simpa [right,smul_sub] using sub_eq_zero.mpr (he.trans hez.symm)
    simpa using lift_add (in_kernel hc hv hk n) hz

private theorem stage_nat (s : R) (M : ModuleCat.{u} Rᵐᵒᵖ) (n : ℕ) :
    stage s M (n:Ordinal.{u}) = {x | lifts s n x} := by
  induction n with
  | zero => simp [stage,lifts,right]
  | succ n ih =>
    rw [Nat.cast_succ]
    conv_lhs => rw [stage,Ordinal.limitRecOn_add_one]
    change ((fun x : M => right x s) '' stage s M (n:Ordinal)) = _
    rw [ih]
    ext x
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨z,by rw [pow_succ,right_mul]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨right z (s^n),⟨z,rfl⟩,by rw [pow_succ,right_mul]⟩

private theorem stage_omega (s : R) (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M omega0 = {x | ∀ n, lifts s n x} := by
  ext x
  conv_lhs => rw [stage,Ordinal.limitRecOn_limit _ _ _ _ Ordinal.isSuccLimit_omega0]
  change (∀ γ < omega0, x∈stage s M γ) ↔ _
  constructor
  · intro h n
    exact (stage_nat s M n ▸ h n (Ordinal.natCast_lt_omega0 n) : x∈{z | lifts s n z})
  · intro h γ hγ
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hγ
    rw [stage_nat]; exact h n

theorem omega_stable {s t : R} {N : ℕ}
    (hc : ∀ n : ℕ, ∃ r : R, (1-s^(N+1)*t)*s^N=r*s^n) (M : ModuleCat.{u} Rᵐᵒᵖ) :
    stage s M omega0 = stage s M (omega0+1) := by
  conv_rhs => rw [stage,Ordinal.limitRecOn_add_one]
  change stage s M omega0 = (fun x : M => right x s) '' stage s M omega0
  rw [stage_omega]
  ext x
  constructor
  · exact coherent_preimage hc
  · rintro ⟨y,hy,rfl⟩ n
    obtain ⟨z,hz⟩ := hy n
    refine ⟨right z s,?_⟩
    change right (right z s) (s^n)=right y s
    rw [←hz,←right_mul,←right_mul,←pow_succ',pow_succ]

end OmegaCriterion

namespace FredholmBound
open OMA.S_mo_360060
noncomputable section
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
abbrev E (k V : Type u) [Field k] [AddCommGroup V] [Module k V] := Module.End k V

/-- In a finite-dimensional quotient the increasing images of the kernels stabilize. -/
private theorem stabilized_mod (s : E k V) (C : Submodule k V)
    [FiniteDimensional k (V ⧸ C)] :
    ∃ N : ℕ, ∀ n : ℕ, LinearMap.ker (s^n) ≤ LinearMap.ker (s^N) ⊔ C := by
  let F : ℕ →o Submodule k (V ⧸ C) := {
    toFun n := (LinearMap.ker (s^n)).map C.mkQ
    monotone' := fun _ _ h => Submodule.map_mono (s.iterateKer.monotone h) }
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian k (V ⧸ C)) F
  refine ⟨N,fun n => ?_⟩
  have le : F n ≤ F N := by
    rcases le_total n N with h|h
    · exact F.monotone h
    · exact (hN n h).ge
  have hx := Submodule.map_le_iff_le_comap.mp le
  change LinearMap.ker (s^n) ≤ ((LinearMap.ker (s^N)).map C.mkQ).comap C.mkQ at hx
  simpa [Submodule.comap_map_eq] using hx

theorem can_bound (s : E k V)
    (h : FiniteDimensional k (LinearMap.range s) ∨ FiniteDimensional k (V ⧸ LinearMap.range s)) :
    ∃ N : ℕ, ∀ n : ℕ, LinearMap.ker (s^n) ≤ LinearMap.ker (s^N) ⊔ LinearMap.range s := by
  rcases h with hf | hf
  · have : FiniteDimensional k (V ⧸ LinearMap.ker s) := Module.Finite.equiv s.quotKerEquivRange.symm
    obtain ⟨N,hn⟩ := stabilized_mod s (LinearMap.ker s)
    have ha : LinearMap.ker s ≤ LinearMap.ker (s^(N+1)) := by
      simpa using s.iterateKer.monotone (show 1≤N+1 by omega)
    refine ⟨N+1,fun n => (hn n).trans ((sup_le (s.iterateKer.monotone (Nat.le_succ N)) ha).trans le_sup_left)⟩
  · exact stabilized_mod s _

/-- Inner inverses turn the kernel bound into a uniform bound on the ranks of all right modules. -/
theorem uniform {A : Subring (E k V)} (s : A)
    (reg : ∀ a : A, ∃ b : A, a*b*a=a)
    (h : FiniteDimensional k (LinearMap.range (s : E k V)) ∨
      FiniteDimensional k (V ⧸ LinearMap.range (s : E k V))) (M : ModuleCat.{u} Aᵐᵒᵖ) :
    stage s M Ordinal.omega0 = stage s M (Ordinal.omega0+1) := by
  let S : E k V := s
  obtain ⟨N,hN⟩ := can_bound S h
  obtain ⟨t,ht⟩ := reg (s^(N+1))
  let w : A := (1-s^(N+1)*t)*s^N
  have kill : ∀ n, LinearMap.ker (S^n) ≤ LinearMap.ker (w : E k V) := by
    intro n
    apply (hN n).trans
    apply sup_le
    · intro v hv
      change (S^N) v=0 at hv
      change (1-S^(N+1)*(t:E k V)) ((S^N) v)=0
      rw [hv,map_zero]
    · rintro v ⟨x,rfl⟩
      have ht' := congrArg (fun a : A => (a : E k V) x) ht
      change (S^(N+1)) ((t:E k V) ((S^(N+1)) x))=(S^(N+1)) x at ht'
      change (S^N) (S x) - (S^(N+1)) ((t:E k V) ((S^N) (S x)))=0
      have he : (S^N) (S x)=(S^(N+1)) x := by rw [pow_succ]; rfl
      rw [he,ht',sub_self]
  apply OmegaCriterion.omega_stable (t:=t) (N:=N)
  intro n
  obtain ⟨b,hb⟩ := reg (s^n)
  refine ⟨w*b,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hx : x-(b : E k V) ((S^n) x)∈LinearMap.ker (S^n) := by
    have he := congrArg (fun c : A => (c : E k V) x) hb
    change (S^n) ((b:E k V) ((S^n) x))=(S^n) x at he
    change (S^n) (x-(b:E k V) ((S^n) x))=0
    rw [map_sub,he,sub_self]
  have hy := kill n hx
  change (w:E k V) (x-(b:E k V) ((S^n) x))=0 at hy
  exact sub_eq_zero.mp (map_sub (w:E k V) _ _ ▸ hy)

end
end FredholmBound

namespace AlgebraicCalkin
open LinearMap
universe u
noncomputable section
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
abbrev E := Module.End k V

/-- The two-sided ideal of all finite-rank linear endomorphisms. -/
def finiteIdeal (k V : Type u) [Field k] [AddCommGroup V] [Module k V] : TwoSidedIdeal (Module.End k V) :=
  TwoSidedIdeal.mk' {f | FiniteDimensional k (range f)}
    (by change FiniteDimensional k (range (0 : Module.End k V)); rw [range_zero]; infer_instance)
    (by intro f g h j
        change FiniteDimensional k (range f) at h
        change FiniteDimensional k (range g) at j
        change FiniteDimensional k (range (f+g))
        exact Submodule.finiteDimensional_of_le (range_add_le f g))
    (by intro f h; change FiniteDimensional k (range (-f)); rw [range_neg]; exact h)
    (by intro f g h
        change FiniteDimensional k (range (f.comp g))
        rw [range_comp]; change FiniteDimensional k (range g) at h
        infer_instance)
    (by intro f g h; change FiniteDimensional k (range f) at h
        exact Submodule.finiteDimensional_of_le (range_comp_le_range g f))

abbrev Q (k V : Type u) [Field k] [AddCommGroup V] [Module k V] := (finiteIdeal k V).ringCon.Quotient
def proj : Module.End k V →+* Q k V := (finiteIdeal k V).ringCon.mk'

theorem zero_iff (s : Module.End k V) : proj s = 0 ↔ FiniteDimensional k (range s) := by
  change (finiteIdeal k V).ringCon.mk' s = (finiteIdeal k V).ringCon.mk' 0 ↔ _
  change (Quotient.mk _ s : (finiteIdeal k V).ringCon.Quotient) = Quotient.mk _ 0 ↔ _
  rw [Quotient.eq]
  change FiniteDimensional k (range (s-0)) ↔ _
  rw [sub_zero]

theorem inner (f : Module.End k V) : ∃ g : Module.End k V, f*g*f=f := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := (range f).subtype.exists_leftInverse_of_injective (range f).ker_subtype
  refine ⟨s.comp p,?_⟩
  ext x
  have hpx := congrArg (fun g : range f →ₗ[k] range f => g (f.rangeRestrict x)) hp
  have hsx := congrArg (fun g : range f →ₗ[k] range f => (g (f.rangeRestrict x):V)) hs
  change p (f x)=f.rangeRestrict x at hpx
  change f (s (f.rangeRestrict x))=f x at hsx
  change f (s (p (f x)))=f x
  rwa [hpx]

theorem cokernel_finite {f g : Module.End k V} (h : proj (f*g)=1) :
    FiniteDimensional k (V ⧸ range f) := by
  let r : Module.End k V := 1-f*g
  have : FiniteDimensional k (range r) := (zero_iff r).mp (by simp [r,h])
  let q := (range f).mkQ.comp (range r).subtype
  apply Module.Finite.of_surjective q
  intro z
  obtain ⟨x,rfl⟩ := (range f).mkQ_surjective z
  refine ⟨⟨r x,mem_range_self _ _⟩,?_⟩
  change (range f).mkQ (x-f (g x))=(range f).mkQ x
  have hh : f (g x)∈ker (range f).mkQ := by rw [Submodule.ker_mkQ]; exact mem_range_self _ _
  rw [map_sub,mem_ker.mp hh,sub_zero]

end
end AlgebraicCalkin

namespace OperatorFractions
noncomputable section
variable {P B : Type*} [CommRing P] [IsDomain P] [Ring B] (φ : P →+* B)

/-- Right fractions with polynomial-type numerators and denominators in a commuting image. -/
def fractions : Subring B where
  carrier := {x | ∃ a b : P, b≠0 ∧ x*φ b=φ a}
  zero_mem' := ⟨0,1,one_ne_zero,by simp⟩
  one_mem' := ⟨1,1,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro x ⟨a,b,hb,hx⟩; exact ⟨-a,b,hb,by simp [hx]⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
    refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_⟩
    rw [add_mul,map_add,map_mul φ a d,map_mul φ c b]
    congr 1
    · rw [map_mul,←mul_assoc,hx]
    · rw [mul_comm b d,map_mul,←mul_assoc,hy]
  mul_mem' := by
    rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
    refine ⟨a*c,d*b,mul_ne_zero hd hb,?_⟩
    have hcd : φ c*φ b=φ b*φ c := by rw [←map_mul,←map_mul,mul_comm]
    calc
      _ = x*(y*φ d)*φ b := by rw [map_mul]; simp only [mul_assoc]
      _ = (x*φ b)*φ c := by rw [hy,mul_assoc,hcd,mul_assoc]
      _ = φ (a*c) := by rw [hx,map_mul]

theorem image_mem (a : P) : φ a∈fractions φ := ⟨a,1,one_ne_zero,by simp⟩

theorem either {x : B} (h : x∈fractions φ) (units : ∀ a, a≠0 → IsUnit (φ a)) :
    x=0 ∨ IsUnit x := by
  obtain ⟨a,b,hb,he⟩ := h
  obtain ⟨v,hv⟩ := units b hb
  by_cases ha : a=0
  · left; apply (units b hb).mul_right_cancel; simp [he,ha]
  · right
    obtain ⟨u,hu⟩ := units a ha
    refine ⟨u*v⁻¹,(units b hb).mul_right_cancel ?_⟩
    rw [he,←hu,←hv]; simp

theorem inv_mem {x y : B} (h : x∈fractions φ) (hn : x≠0)
    (hy : y*x=1) (units : ∀ a, a≠0 → IsUnit (φ a)) : y∈fractions φ := by
  obtain ⟨a,b,hb,he⟩ := h
  have ha : a≠0 := by
    intro hz
    apply hn
    apply (units b hb).mul_right_cancel
    simp [he,hz]
  exact ⟨b,a,ha,by rw [←he,←mul_assoc,hy,one_mul]⟩

end
end OperatorFractions

namespace FractionBound
open AlgebraicCalkin OperatorFractions OMA.S_mo_360060
noncomputable section
universe u
variable {k V P : Type u} [Field k] [AddCommGroup V] [Module k V] [CommRing P] [IsDomain P]
variable (φ : P →+* Q k V) (units : ∀ a, a≠0 → IsUnit (φ a))

abbrev algebra : Subring (Module.End k V) := (fractions φ).comap proj

include units

theorem regular (f : algebra φ) : ∃ g : algebra φ, f*g*f=f := by
  obtain ⟨b,hb⟩ := inner (f : Module.End k V)
  have hf : proj (f:Module.End k V)∈fractions φ := f.2
  rcases either φ hf units with hz|hu
  · let g : algebra φ := ⟨b*(f:Module.End k V)*b,by
      change proj (b*(f:Module.End k V)*b) ∈ fractions φ
      simp [hz]⟩
    refine ⟨g,Subtype.ext ?_⟩
    change (f:Module.End k V)*(b*f*b)*f=f
    calc
      _ = ((f:Module.End k V)*b*f)*b*f := by simp only [mul_assoc]
      _ = f := by rw [hb,hb]
  · by_cases hz : proj (f:Module.End k V)=0
    · have hall (x : Q k V) : x=0 := by
        apply hu.mul_right_cancel; simp [hz]
      exact ⟨⟨b,by change proj b∈fractions φ; rw [hall (proj b)]; exact (fractions φ).zero_mem⟩,Subtype.ext hb⟩
    · have he := congrArg (proj (k:=k) (V:=V)) hb
      simp only [map_mul] at he
      have hy : proj b * proj (f:Module.End k V)=1 :=
        hu.mul_left_cancel (by rwa [←mul_assoc,mul_one])
      exact ⟨⟨b,inv_mem φ hf hz hy units⟩,Subtype.ext hb⟩

theorem ranks_bounded : ¬unboundedRanks (algebra φ) := by
  rintro ⟨s,hs⟩
  obtain ⟨M,hm⟩ := hs Ordinal.omega0
  apply hm
  apply FredholmBound.uniform s (regular φ units)
  rcases either φ s.2 units with hz|hu
  · exact Or.inl ((zero_iff _).mp hz)
  · obtain ⟨b,hb⟩ := inner (s:Module.End k V)
    have he := congrArg (proj (k:=k) (V:=V)) hb
    simp only [map_mul] at he
    apply Or.inr
    apply cokernel_finite (g:=b)
    rw [map_mul]
    exact hu.mul_right_cancel (by rwa [one_mul])

end
end FractionBound

namespace PolynomialRankExample
open Polynomial AlgebraicCalkin FractionBound OMA.S_mo_360060
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev mult : k[X] →+* Module.End k k[X] := (Algebra.lmul k k[X]).toRingHom
abbrev symbol : k[X] →+* Q k k[X] := proj.comp (mult k)
abbrev A := algebra (symbol k)

theorem split {p : k[X]} (hp : p ≠ 0) : ∃ g : Module.End k k[X], g * mult k p = 1 := by
  apply (mult k p).exists_leftInverse_of_injective
  apply LinearMap.ker_eq_bot.mpr
  intro x y h
  exact mul_left_cancel₀ hp (show p*x=p*y from h)

theorem symbol_units (p : k[X]) (hp : p ≠ 0) : IsUnit (symbol k p) := by
  obtain ⟨g,hg⟩ := split k hp
  let r : Module.End k k[X] := 1-mult k p*g
  have kills (x : k[X]) : r (p*x)=0 := by
    have he := congrArg (fun t : Module.End k k[X] => t x) hg
    change g (p*x)=x at he
    change p*x-p*(g (p*x))=0
    rw [he,sub_self]
  have hmod (x : k[X]) : r (x%p)=r x := by
    calc
      _ = r (x%p) + r (p*(x/p)) := by rw [kills,add_zero]
      _ = r x := by rw [←map_add,EuclideanDomain.mod_add_div]
  have finite : FiniteDimensional k (LinearMap.range r) := by
    apply Submodule.finiteDimensional_of_le (S₂ := (degreeLT k p.natDegree).map r)
    rintro _ ⟨x,rfl⟩
    refine ⟨x%p,mem_degreeLT.mpr ?_,hmod x⟩
    simpa [degree_eq_natDegree hp] using degree_mod_lt x hp
  have hfg := (zero_iff r).mpr finite
  change proj (1-mult k p*g)=0 at hfg
  rw [map_sub,map_one,sub_eq_zero] at hfg
  refine ⟨⟨proj (mult k p),proj g,?_,?_⟩,rfl⟩
  · rw [←map_mul,hfg]
  · rw [←map_mul,hg,map_one]

/-- A left inverse which is not a right inverse gives strict descent at every finite stage. -/
theorem strict_regular {S : Type*} [Ring S] {s t : S} (hst : s*t=1) (hts : t*s≠1) :
    infiniteRegularRank S := by
  have hp (n : ℕ) : s^n*t^n=1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ s,pow_succ' t]
      calc
        _ = s^n*(s*t)*t^n := by simp only [mul_assoc]
        _ = 1 := by rw [hst,mul_one,ih]
  refine ⟨s,fun n he => ?_⟩
  have hn : s^n ∈ Set.range (fun a : S => a*s^n) := ⟨1,one_mul _⟩
  rw [he] at hn
  obtain ⟨a,ha⟩ := hn
  have h1 := congrArg (fun z : S => z*t^n) ha
  change (a*s^(n+1))*t^n=s^n*t^n at h1
  rw [pow_succ' s, mul_assoc, mul_assoc, hp, mul_one] at h1
  have hat : a=t := by
    calc
      a = a*(s*t) := by rw [hst,mul_one]
      _ = t := by rw [←mul_assoc,h1,one_mul]
  exact hts (hat ▸ h1)

theorem counterexample :
    (∃ a b : A k, a*b≠b*a) ∧ infiniteRegularRank (A k) ∧ ¬unboundedRanks (A k) := by
  obtain ⟨g,hg⟩ := split k (X_ne_zero (R:=k))
  let t : A k := ⟨mult k X,OperatorFractions.image_mem (symbol k) X⟩
  let s : A k := ⟨g,by
    change ∃ a b : k[X], b ≠ 0 ∧ proj g * symbol k b = symbol k a
    refine ⟨1,X,X_ne_zero,?_⟩
    rw [map_one]
    change proj g * proj (mult k X)=1
    rw [←map_mul,hg,map_one]⟩
  have hst : s*t=1 := Subtype.ext hg
  have hts : t*s≠1 := by
    intro he
    have h := congrArg (fun q : A k => (q : Module.End k k[X]) 1) he
    change X*g 1=1 at h
    have hz := congrArg (fun q : k[X] => q.coeff 0) h
    simp at hz
  exact ⟨⟨s,t,fun eq => hts (eq ▸ hst)⟩,strict_regular hst hts,ranks_bounded (symbol k) (symbol_units k)⟩

end
end PolynomialRankExample

namespace DivisibilityAnswers
open OMA.S_mo_360060
universe u

/-- The universal implications from Questions 1 and 2 each fail. -/
theorem both_negative :
    (¬ ∀ (R : Type u) [Ring R],
      (∃ a b : R, a*b≠b*a) → infiniteRegularRank R → unboundedRanks R) ∧
    (¬ ∀ (R : Type u) [Ring R], properClassOfPointedModules R → unboundedRanks R) := by
  constructor
  · intro h
    obtain ⟨hn,hi,hb⟩ := PolynomialRankExample.counterexample RankTree.K.{u}
    exact hb (h _ hn hi)
  · intro h
    exact RankExample.bounded (h RankExample.R RankExample.many_classes)

end DivisibilityAnswers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360060.main) := by
  intro h
  exact DivisibilityAnswers.both_negative.1 (fun R _ => (h R).1)
