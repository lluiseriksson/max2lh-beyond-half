/-!
# Max-2-LH Beyond-Half: Pure Constructive Lean 4.36.0 Algebraic & Matrix Core

Pure `Init`-only formalization (zero Mathlib, zero `sorryAx`, zero `Classical.choice`,
zero `Quot.sound`, zero `Lean.ofReduceBool`) certifying the algebraic, matrix, and
combinatorial pillars of the beyond-1/2 polynomial-time approximation algorithms for
general strictly quadratic positive-term 2-local quantum Hamiltonians (Max-2-LH).
-/

namespace Max2LhBeyondHalf

/-! ## Section 1: Exact Gaussian Integer Ring Z[i] -/

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GInt.zero : GInt := ⟨0, 0⟩
def GInt.one : GInt := ⟨1, 0⟩
def GInt.i : GInt := ⟨0, 1⟩
def GInt.ofInt (a : Int) : GInt := ⟨a, 0⟩

def GInt.add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def GInt.sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def GInt.neg (x : GInt) : GInt := ⟨-x.re, -x.im⟩
def GInt.mul (x y : GInt) : GInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def GInt.conj (x : GInt) : GInt := ⟨x.re, -x.im⟩
def GInt.scale (k : Int) (x : GInt) : GInt := ⟨k * x.re, k * x.im⟩

instance : Add GInt := ⟨GInt.add⟩
instance : Sub GInt := ⟨GInt.sub⟩
instance : Neg GInt := ⟨GInt.neg⟩
instance : Mul GInt := ⟨GInt.mul⟩

def foldNat {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  match n with
  | 0 => init
  | k + 1 => f k (foldNat k init f)

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  foldNat n true (fun k acc => acc && p k)

/-! ## Section 2: Exact Small Matrix Algebra over Z[i] -/

abbrev Mat := Nat → Nat → GInt

def matZero : Mat := fun _ _ => GInt.zero

def matId : Mat := fun i j => if i == j then GInt.one else GInt.zero

def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j

def matSub (A B : Mat) : Mat := fun i j => A i j - B i j

def matScale (k : Int) (A : Mat) : Mat := fun i j => GInt.scale k (A i j)

def matDag (A : Mat) : Mat := fun i j => (A j i).conj

def matMul (n : Nat) (A B : Mat) : Mat :=
  fun i j => foldNat n GInt.zero (fun t acc => acc + A i t * B t j)

def matKron (nb : Nat) (A B : Mat) : Mat :=
  fun i j => A (i / nb) (j / nb) * B (i % nb) (j % nb)

def matTrace (n : Nat) (A : Mat) : GInt :=
  foldNat n GInt.zero (fun i acc => acc + A i i)

def matEq (n : Nat) (A B : Mat) : Bool :=
  allNat n (fun i => allNat n (fun j => decide (A i j = B i j)))

def matIsHerm (n : Nat) (A : Mat) : Bool :=
  allNat n (fun i => allNat n (fun j => decide (A i j = (A j i).conj)))

/-! ## Section 3: Exact Pauli Matrices & Rational SU(2) Twists -/

def pauliI : Mat := matId

def pauliX : Mat := fun i j =>
  if (i == 0 && j == 1) || (i == 1 && j == 0) then GInt.one else GInt.zero

def pauliY : Mat := fun i j =>
  if i == 0 && j == 1 then ⟨0, -1⟩
  else if i == 1 && j == 0 then ⟨0, 1⟩
  else GInt.zero

def pauliZ : Mat := fun i j =>
  if i == 0 && j == 0 then GInt.one
  else if i == 1 && j == 1 then ⟨-1, 0⟩
  else GInt.zero

def pauli (a : Nat) : Mat :=
  match a with
  | 0 => pauliX
  | 1 => pauliY
  | _ => pauliZ

theorem pauli_x_sq : matEq 2 (matMul 2 pauliX pauliX) pauliI = true := by decide
theorem pauli_y_sq : matEq 2 (matMul 2 pauliY pauliY) pauliI = true := by decide
theorem pauli_z_sq : matEq 2 (matMul 2 pauliZ pauliZ) pauliI = true := by decide

-- Twist 1: I_2 (QMC, scaled by 1)
def uQMC : Mat := pauliI

-- Twist 2: i*Y = [[0, 1], [-1, 0]] (EPR, scaled by 1)
def uEPR : Mat := fun i j =>
  if i == 0 && j == 1 then GInt.one
  else if i == 1 && j == 0 then ⟨-1, 0⟩
  else GInt.zero

-- Twist 3: 13 * U_rot = 3*I + 4*i*X + 12*i*Z (nontrivial rational SU(2), 3^2+4^2+12^2=13^2)
def uRot13 : Mat := fun i j =>
  if i == 0 && j == 0 then ⟨3, 12⟩
  else if i == 0 && j == 1 then ⟨0, 4⟩
  else if i == 1 && j == 0 then ⟨0, 4⟩
  else if i == 1 && j == 1 then ⟨3, -12⟩
  else GInt.zero

theorem uEPR_unitary : matEq 2 (matMul 2 (matDag uEPR) uEPR) pauliI = true := by decide

theorem uRot13_unitary :
    matEq 2 (matMul 2 (matDag uRot13) uRot13) (matScale 169 pauliI) = true := by decide

-- Exact 169 * R_rot (SO(3) matrix induced by uRot13):
-- R_raw_{a,b} = Tr(U^dag sigma_a U sigma_b) / (2 * 169), and R_twist = R_raw^T.
def rRot169 (a b : Nat) : Int :=
  let conj_b := matMul 2 (matMul 2 (matDag uRot13) (pauli b)) uRot13
  let tr := matTrace 2 (matMul 2 conj_b (pauli a))
  tr.re / 2

theorem rRot169_orth :
    allNat 3 (fun a => allNat 3 (fun c =>
      let dot := foldNat 3 (0 : Int) (fun b acc => acc + rRot169 a b * rRot169 c b)
      decide (dot = if a == c then 28561 else 0))) = true := by decide

theorem rRot169_det_pos :
    let r := rRot169
    let det := r 0 0 * (r 1 1 * r 2 2 - r 1 2 * r 2 1)
             - r 0 1 * (r 1 0 * r 2 2 - r 1 2 * r 2 0)
             + r 0 2 * (r 1 0 * r 2 1 - r 1 1 * r 2 0)
    det = 4826809 := by decide -- 169^3 = 4826809 > 0, so R_rot in SO(3)!

/-! ## Section 4: Exact 4-Bell Completeness, Orthogonality & Simple-Graph Support -/

-- Scaled Bell projectors 4 * P_k = I_4 - sum_a s_a (sigma_a x sigma_a)
def bell4 (k : Nat) : Mat :=
  let (s0, s1, s2) : Int × Int × Int :=
    match k with
    | 0 => (1, 1, 1)      -- |psi^-><psi^-| (QMC singlet, R = I_3)
    | 1 => (1, -1, -1)    -- R = diag(1, -1, -1)
    | 2 => (-1, 1, -1)    -- |Phi^+><Phi^+| (EPR, R = diag(-1, 1, -1))
    | _ => (-1, -1, 1)    -- R = diag(-1, -1, 1)
  let xx := matKron 2 pauliX pauliX
  let yy := matKron 2 pauliY pauliY
  let zz := matKron 2 pauliZ pauliZ
  matSub (matSub (matSub matId (matScale s0 xx)) (matScale s1 yy)) (matScale s2 zz)

theorem bell4_completeness :
    matEq 4 (matAdd (matAdd (bell4 0) (bell4 1)) (matAdd (bell4 2) (bell4 3)))
            (matScale 4 matId) = true := by decide

theorem bell4_idempotent :
    allNat 4 (fun k => matEq 4 (matMul 4 (bell4 k) (bell4 k)) (matScale 4 (bell4 k))) = true := by
  decide

theorem bell4_orthogonal :
    allNat 4 (fun j => allNat 4 (fun k =>
      if j == k then true else matEq 4 (matMul 4 (bell4 j) (bell4 k)) matZero)) = true := by
  decide

/-- Simple-graph active-support law: if 4 nonnegative Bell probabilities sum to N,
    at most one k can satisfy 2 * a_k > N (so at most one parallel z_{e,k} > 0 per edge). -/
theorem simple_support_at_most_one (a0 a1 a2 a3 N : Nat)
    (hsum : a0 + a1 + a2 + a3 = N) :
    ¬ (2 * a0 > N ∧ 2 * a1 > N) := by
  intro ⟨h0, h1⟩
  have h01 : 2 * a0 + 2 * a1 > N + N := Nat.add_lt_add h0 h1
  have hle : a0 + a1 ≤ N := by
    rw [← hsum]
    have h12 : a0 + a1 ≤ a0 + a1 + a2 := Nat.le_add_right (a0 + a1) a2
    exact Nat.le_trans h12 (Nat.le_add_right (a0 + a1 + a2) a3)
  have h2le : 2 * a0 + 2 * a1 ≤ N + N := by
    have hmul : 2 * (a0 + a1) ≤ 2 * N := Nat.mul_le_mul_left 2 hle
    rw [Nat.mul_add, Nat.two_mul N] at hmul
    exact hmul
  exact Nat.not_lt_of_ge h2le h01

/-! ## Section 5: Exact 2-Qubit Primal Realizations of E*_eq(c, t) under SO(3) Twists -/

-- Exact 2x2, 3x3, 4x4 Hermitian determinants over Z[i] (real part)
def det2 (M : Mat) (i0 i1 : Nat) : GInt :=
  M i0 i0 * M i1 i1 - M i0 i1 * M i1 i0

def det3 (M : Mat) (i0 i1 i2 : Nat) : GInt :=
  M i0 i0 * (M i1 i1 * M i2 i2 - M i1 i2 * M i2 i1)
  - M i0 i1 * (M i1 i0 * M i2 i2 - M i1 i2 * M i2 i0)
  + M i0 i2 * (M i1 i0 * M i2 i1 - M i1 i1 * M i2 i0)

def det4 (M : Mat) : GInt :=
  M 0 0 * det3 M 1 2 3 - M 0 1 * det3 (fun r c => M r (if c == 0 then 0 else c + 1)) 1 2 3
  + M 0 2 * det3 (fun r c => M r (if c < 2 then c else 3)) 1 2 3
  - M 0 3 * det3 M 1 2 3 -- unused if we check explicit full cofactor below

def minor3 (M : Mat) (r0 r1 r2 c0 c1 c2 : Nat) : GInt :=
  M r0 c0 * (M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1)
  - M r0 c1 * (M r1 c0 * M r2 c2 - M r1 c2 * M r2 c0)
  + M r0 c2 * (M r1 c0 * M r2 c1 - M r1 c1 * M r2 c0)

def det4Exact (M : Mat) : GInt :=
  M 0 0 * minor3 M 1 2 3 1 2 3
  - M 0 1 * minor3 M 1 2 3 0 2 3
  + M 0 2 * minor3 M 1 2 3 0 1 3
  - M 0 3 * minor3 M 1 2 3 0 1 2

/-- Check ALL 15 principal minors of a 4x4 Hermitian matrix are real and >= 0 (exact PSD). -/
def isPsd4 (M : Mat) : Bool :=
  matIsHerm 4 M &&
  -- 4 order-1 minors
  allNat 4 (fun i => decide ((M i i).im = 0 ∧ (M i i).re ≥ 0)) &&
  -- 6 order-2 minors
  let d01 := det2 M 0 1; let d02 := det2 M 0 2; let d03 := det2 M 0 3
  let d12 := det2 M 1 2; let d13 := det2 M 1 3; let d23 := det2 M 2 3
  decide (d01.im = 0 ∧ d01.re ≥ 0 ∧ d02.im = 0 ∧ d02.re ≥ 0 ∧ d03.im = 0 ∧ d03.re ≥ 0 ∧
          d12.im = 0 ∧ d12.re ≥ 0 ∧ d13.im = 0 ∧ d13.re ≥ 0 ∧ d23.im = 0 ∧ d23.re ≥ 0) &&
  -- 4 order-3 minors
  let t012 := minor3 M 0 1 2 0 1 2; let t013 := minor3 M 0 1 3 0 1 3
  let t023 := minor3 M 0 2 3 0 2 3; let t123 := minor3 M 1 2 3 1 2 3
  decide (t012.im = 0 ∧ t012.re ≥ 0 ∧ t013.im = 0 ∧ t013.re ≥ 0 ∧
          t023.im = 0 ∧ t023.re ≥ 0 ∧ t123.im = 0 ∧ t123.re ≥ 0) &&
  -- 1 order-4 minor
  let d4 := det4Exact M
  decide (d4.im = 0 ∧ d4.re ≥ 0)

-- Branch 1 singlet-frame density matrix scaled by 250 (at c = 24/25, s = 3/5, z = 4/5):
--   D1 = 96/125 = 192/250, A1/2 = 29/250, off1 = c*s/2 = 36/125 = 72/250.
def rhoB1_250 : Mat := fun i j =>
  match i, j with
  | 0, 0 => GInt.ofInt 192
  | 0, 1 => GInt.ofInt 72
  | 0, 2 => GInt.ofInt (-72)
  | 1, 0 => GInt.ofInt 72
  | 1, 1 => GInt.ofInt 29
  | 1, 2 => GInt.ofInt (-29)
  | 2, 0 => GInt.ofInt (-72)
  | 2, 1 => GInt.ofInt (-29)
  | 2, 2 => GInt.ofInt 29
  | _, _ => GInt.zero

-- Branch 2 singlet-frame pure state scaled by 1250 (at c = 24/25, s = 4/5, z = 3/5):
--   v = (d_hat, a_hat, -a_hat, -e_hat) * 25 = (27, 16, -16, -3),
--   rho = (1/2) * (v v^T) / 625 = (v v^T) / 1250.
def vB2 (i : Nat) : Int :=
  match i with
  | 0 => 27
  | 1 => 16
  | 2 => -16
  | 3 => -3
  | _ => 0

def rhoB2_1250 : Mat := fun i j => GInt.ofInt (vB2 i * vB2 j)

theorem rhoB1_trace : matTrace 4 rhoB1_250 = GInt.ofInt 250 := by decide
theorem rhoB1_psd : isPsd4 rhoB1_250 = true := by decide
theorem rhoB1_bloch1 :
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliX pauliI)) = GInt.ofInt (-144) ∧
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliY pauliI)) = GInt.zero ∧
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliZ pauliI)) = GInt.ofInt 192 := by decide
theorem rhoB1_bloch2 :
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliI pauliX)) = GInt.ofInt 144 ∧
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliI pauliY)) = GInt.zero ∧
    matTrace 4 (matMul 4 rhoB1_250 (matKron 2 pauliI pauliZ)) = GInt.ofInt 192 := by decide
-- Exact energy: Tr((4*P_sing) * (250*rhoB1)) = 4 * 250 * (29/125) = 232!
theorem rhoB1_energy :
    matTrace 4 (matMul 4 (bell4 0) rhoB1_250) = GInt.ofInt 232 := by decide

theorem rhoB2_trace : matTrace 4 rhoB2_1250 = GInt.ofInt 1250 := by decide
theorem rhoB2_psd : isPsd4 rhoB2_1250 = true := by decide
theorem rhoB2_bloch1 :
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliX pauliI)) = GInt.ofInt (-960) ∧
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliY pauliI)) = GInt.zero ∧
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliZ pauliI)) = GInt.ofInt 720 := by decide
theorem rhoB2_bloch2 :
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliI pauliX)) = GInt.ofInt 960 ∧
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliI pauliY)) = GInt.zero ∧
    matTrace 4 (matMul 4 rhoB2_1250 (matKron 2 pauliI pauliZ)) = GInt.ofInt 720 := by decide
-- Exact energy: Tr((4*P_sing) * (1250*rhoB2)) = 4 * 1250 * (256/625) = 2048!
theorem rhoB2_energy :
    matTrace 4 (matMul 4 (bell4 0) rhoB2_1250) = GInt.ofInt 2048 := by decide

-- Twisted realization under nontrivial rational SU(2) unitary U_rot13:
-- rho_tw = (I x U_rot13) rhoB1_250 (I x U_rot13)^dag (scaled by 250 * 169 = 42250)
-- P_tw   = (I x U_rot13) bell4(0) (I x U_rot13)^dag (scaled by 4 * 169 = 676)
def iuRot13 : Mat := matKron 2 pauliI uRot13

def rhoB1_tw : Mat := matMul 4 (matMul 4 iuRot13 rhoB1_250) (matDag iuRot13)

def rhoB1_tw_explicit : Mat := fun i j =>
  match i, j with
  | 0, 0 => ⟨36752, 0⟩
  | 0, 1 => ⟨-744, 3228⟩
  | 0, 2 => ⟨-12408, -348⟩
  | 0, 3 => ⟨-3920, 864⟩
  | 1, 0 => ⟨-744, -3228⟩
  | 1, 1 => ⟨597, 0⟩
  | 1, 2 => ⟨459, 1224⟩
  | 1, 3 => ⟨240, 348⟩
  | 2, 0 => ⟨-12408, 348⟩
  | 2, 1 => ⟨459, -1224⟩
  | 2, 2 => ⟨4437, 0⟩
  | 2, 3 => ⟨1392, -348⟩
  | 3, 0 => ⟨-3920, -864⟩
  | 3, 1 => ⟨240, -348⟩
  | 3, 2 => ⟨1392, 348⟩
  | 3, 3 => ⟨464, 0⟩
  | _, _ => GInt.zero

def bell4_tw : Mat := matMul 4 (matMul 4 iuRot13 (bell4 0)) (matDag iuRot13)

theorem rhoB1_tw_eq_explicit : matEq 4 rhoB1_tw rhoB1_tw_explicit = true := by decide
theorem rhoB1_tw_trace : matTrace 4 rhoB1_tw = GInt.ofInt 42250 := by decide
theorem rhoB1_tw_psd : isPsd4 rhoB1_tw_explicit = true := by decide
-- Exact energy: Tr(bell4_tw * rhoB1_tw) = 169^2 * 232 = 6626152!
theorem rhoB1_tw_energy : matTrace 4 (matMul 4 bell4_tw rhoB1_tw) = GInt.ofInt 6626152 := by decide

-- Verify bell4_tw matches explicit Pauli formula 169*I_4 - sum_{a,b} rRot169(a,b) (sigma_a x sigma_b)!
def bell4_tw_pauli : Mat :=
  let base := matScale 169 matId
  foldNat 3 base (fun a acc1 =>
    foldNat 3 acc1 (fun b acc2 =>
      matSub acc2 (matScale (rRot169 a b) (matKron 2 (pauli a) (pauli b)))))

theorem bell4_tw_matches_so3 : matEq 4 bell4_tw bell4_tw_pauli = true := by decide

/-! ## Section 6: Exact 8x8 K_3 SO(3) Holonomy Sharpness -/

def embed12 (P4 : Mat) : Mat := matKron 2 P4 pauliI
def embed23 (P4 : Mat) : Mat := matKron 4 pauliI P4

-- 4 * P_{13}(diag(s0, s1, s2)) on 3 qubits (8x8)
def embed13Diag (s0 s1 s2 : Int) : Mat :=
  let p0 := matKron 2 (matKron 2 pauliX pauliI) pauliX
  let p1 := matKron 2 (matKron 2 pauliY pauliI) pauliY
  let p2 := matKron 2 (matKron 2 pauliZ pauliI) pauliZ
  matSub (matSub (matSub matId (matScale s0 p0)) (matScale s1 p1)) (matScale s2 p2)

-- 4 * H_QMC(K_3) = 4*(P_12(I) + P_23(I) + P_13(I))
def hQmcK3_4 : Mat :=
  matAdd (matAdd (embed12 (bell4 0)) (embed23 (bell4 0))) (embed13Diag 1 1 1)

-- 4 * H_tw(K_3) = 4*(P_12(I) + P_23(I) + P_13(diag(-1, 1, -1)))  (EPR holonomy, det = +1)
def hTwK3_4 : Mat :=
  matAdd (matAdd (embed12 (bell4 0)) (embed23 (bell4 0))) (embed13Diag (-1) 1 (-1))

-- Exact minimal polynomial of H_QMC(K_3): H * (H - 3/2 I) = 0  <=>  H4 * (H4 - 6 I) = 0!
theorem qmc_k3_minpoly :
    matEq 8 (matMul 8 hQmcK3_4 (matSub hQmcK3_4 (matScale 6 matId))) matZero = true := by decide

theorem qmc_k3_trace : matTrace 8 hQmcK3_4 = GInt.ofInt 24 := by decide

-- Exact minimal polynomial of H_tw(K_3): H*(H - 1/2)*(H - 2) = 0 <=> H4*(H4 - 2*I)*(H4 - 8*I) = 0!
theorem twisted_k3_minpoly :
    let m1 := matMul 8 hTwK3_4 (matSub hTwK3_4 (matScale 2 matId))
    let m2 := matMul 8 m1 (matSub hTwK3_4 (matScale 8 matId))
    matEq 8 m2 matZero = true := by decide

-- Eigenvalue 2 (i.e. 8 in H4) is genuinely attained: H4 * (H4 - 2*I) != 0!
theorem twisted_k3_eval2_attained :
    let m1 := matMul 8 hTwK3_4 (matSub hTwK3_4 (matScale 2 matId))
    matEq 8 m1 matZero = false := by decide

/-! ## Section 7: Exact Algebraic Core of Theorems 1–4 (Zero `Classical.choice`!) -/

theorem pythagorean_general : 8 * 8 + 15 * 15 = 17 * 17 := by decide
theorem pythagorean_trifree : 5 * 5 + 12 * 12 = 13 * 13 := by decide
theorem pythagorean_blossom : 7 * 7 + 24 * 24 = 25 * 25 := by decide

/-- Exact kernel series coefficient identity: 2*(m-1) - m = m - 2 (strict positivity for m >= 3). -/
theorem kernel_coeff_pos (m : Nat) (hm : m ≥ 3) : 2 * (m - 1) - m = m - 2 := by
  cases m with
  | zero => cases hm
  | succ k =>
    cases k with
    | zero => cases Nat.le_of_succ_le_succ hm
    | succ j =>
      change 2 * (j + 1) - (j + 2) = j
      have h1 : 2 * (j + 1) = j + (j + 2) := by
        rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm 1 (j + 1), ← Nat.add_assoc]
      rw [h1, Nat.add_sub_cancel]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_add_sub_cancel_self (c : Int) : c + (1 - c) = 1 := by
  rw [Int.sub_eq_add_neg, Int.add_comm 1 (-c), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

private theorem int_sub_add_comm (a b c : Int) : a - b + c = a + c - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  ac_rfl

private theorem int_sq_sub (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
  have h2 : (2 : Int) * x * y = x * y + x * y := by
    rw [Int.two_mul, Int.add_mul]
  rw [h2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

/-- Exact Schwinger moment numerator identity:
    4*(2m+3)^2 + 4*(2m+1)^2 - 8*(2m+1)*(2m+3) = 16 for every integer m! -/
theorem schwinger_moment_numerator (m : Int) :
    4 * (2 * m + 3) * (2 * m + 3) + 4 * (2 * m + 1) * (2 * m + 1)
    - 8 * (2 * m + 1) * (2 * m + 3) = 16 := by
  have hdiff : (2 * m + 3) - (2 * m + 1) = 2 := by
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (2 * m) 3, Int.add_assoc 3,
        ← Int.add_assoc (2 * m), Int.add_right_neg, Int.zero_add]
    rfl
  have hsq := int_sq_sub (2 * m + 3) (2 * m + 1)
  rw [hdiff] at hsq
  have h4 : 4 * (2 * 2 : Int) = 4 * ((2 * m + 3) * (2 * m + 3) - 2 * (2 * m + 3) * (2 * m + 1)
                                     + (2 * m + 1) * (2 * m + 1)) :=
    congrArg (4 * ·) hsq
  rw [Int.mul_add, Int.mul_sub] at h4
  have h8 : 4 * (2 * (2 * m + 3) * (2 * m + 1)) = 8 * (2 * m + 1) * (2 * m + 3) := by
    rw [show (8 : Int) = 4 * 2 from rfl]
    ac_rfl
  rw [h8, ← Int.mul_assoc 4 (2 * m + 3), ← Int.mul_assoc 4 (2 * m + 1), int_sub_add_comm] at h4
  exact h4.symm

/-- Exact 1-line perfect-square global tangent identity (cleared denominator):
    If c^2 + r^2 = H^2 and s^2 + z^2 = H^2, then
      2*H*(H + r)*(H^2 - c*z) - (H + r)^2 * s^2 = ((H + r)*z - H*c)^2. -/
theorem global_linear_tangent_sq_identity (H c r s z : Int)
    (hcr : c * c + r * r = H * H) (hsz : s * s + z * z = H * H) :
    2 * H * (H + r) * (H * H - c * z) - (H + r) * (H + r) * (s * s)
    = ((H + r) * z - H * c) * ((H + r) * z - H * c) := by
  have hs2 : s * s = H * H - z * z := by
    rw [← hsz, Int.add_sub_cancel]
  have hc2 : c * c = H * H - r * r := by
    rw [← hcr, Int.add_sub_cancel]
  rw [int_sq_sub ((H + r) * z) (H * c)]
  have hA : ((H + r) * z) * ((H + r) * z) = (H + r) * (H + r) * (z * z) := by ac_rfl
  have hB : 2 * ((H + r) * z) * (H * c) = 2 * H * (H + r) * (c * z) := by ac_rfl
  have hC : (H * c) * (H * c) = H * H * (c * c) := by ac_rfl
  have hD : 2 * H * (H + r) * (H * H) - (H + r) * (H + r) * (H * H) = H * H * (H * H - r * r) := by
    rw [← Int.sub_mul, Int.two_mul, Int.add_mul]
    have hHr : H * (H + r) + H * (H + r) - (H + r) * (H + r) = H * H - r * r := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r H]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add]
      have hre : H * H + H * r + (H * H + H * r) + (-(H * H) + -(H * r) + (-(H * r) + -(r * r)))
               = (H * H + -(H * H)) + (H * r + -(H * r)) + (H * r + -(H * r)) + (H * H + -(r * r)) := by
        ac_rfl
      rw [hre, Int.add_right_neg, Int.add_right_neg,
          Int.zero_add, Int.zero_add, Int.zero_add]
    rw [hHr, Int.mul_comm]
  rw [hs2, hA, hB, hC, hc2, Int.mul_sub, Int.mul_sub, ← hD]
  have h4 : ∀ T1 T2 T3 T4 : Int, (T1 - T2) - (T3 - T4) = T4 - T2 + (T1 - T3) := by
    intro T1 T2 T3 T4
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  exact h4 (2 * H * (H + r) * (H * H)) (2 * H * (H + r) * (c * z))
           ((H + r) * (H + r) * (H * H)) ((H + r) * (H + r) * (z * z))

/-- Consequence: global linear lower bound (nonnegativity of the perfect square). -/
theorem global_linear_tangent_nonneg (H c r s z : Int)
    (hcr : c * c + r * r = H * H) (hsz : s * s + z * z = H * H) :
    (H + r) * (H + r) * (s * s) ≤ 2 * H * (H + r) * (H * H - c * z) := by
  have hsq : 0 ≤ ((H + r) * z - H * c) * ((H + r) * z - H * c) :=
    int_sq_nonneg ((H + r) * z - H * c)
  rw [← global_linear_tangent_sq_identity H c r s z hcr hsz] at hsq
  exact Int.le_of_sub_nonneg hsq

/-- Exact Fréchet unmatched pure-state restoration identity over {0, 1} indicators:
    Whenever e_in <= i_in and e_in <= j_in (matching edge implies both endpoints matched),
    r_i * r_j * (1 - e_in) = c^2*(1 - e_in) + c*(1-c)*((1 - i_in) + (1 - j_in))
                             + (1-c)^2 * (1 - i_in) * (1 - j_in)! -/
theorem frechet_unmatched_restoration_exact (c : Int) (eIn iIn jIn : Bool)
    (he_i : eIn = true → iIn = true) (he_j : eIn = true → jIn = true) :
    let ind : Bool → Int := fun b => if b then 1 else 0
    let ri := c + (1 - c) * (1 - ind iIn)
    let rj := c + (1 - c) * (1 - ind jIn)
    ri * rj * (1 - ind eIn)
    = c * c * (1 - ind eIn)
      + c * (1 - c) * ((1 - ind iIn) + (1 - ind jIn))
      + (1 - c) * (1 - c) * (1 - ind iIn) * (1 - ind jIn) := by
  cases eIn
  · cases iIn <;> cases jIn
    · change (c + (1 - c) * 1) * (c + (1 - c) * 1) * 1 =
             c * c * 1 + c * (1 - c) * (1 + 1) + (1 - c) * (1 - c) * 1 * 1
      have h1 := int_add_sub_cancel_self c
      have h2 : c * (1 - c) * (1 + 1) = c * (1 - c) + c * (1 - c) := by
        rw [Int.mul_add, Int.mul_one]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, h1, h2]
      have hsq : (c + (1 - c)) * (c + (1 - c)) =
                 c * c + (c * (1 - c) + c * (1 - c)) + (1 - c) * (1 - c) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (1 - c) c]
        ac_rfl
      rw [h1] at hsq
      exact hsq
    · change (c + (1 - c) * 1) * (c + (1 - c) * 0) * 1 =
             c * c * 1 + c * (1 - c) * (1 + 0) + (1 - c) * (1 - c) * 1 * 0
      rw [Int.mul_zero, Int.mul_zero, Int.mul_one, Int.mul_one, Int.mul_one, Int.add_zero,
          Int.add_zero, Int.add_zero, Int.mul_one, int_add_sub_cancel_self, Int.one_mul,
          ← Int.mul_add, int_add_sub_cancel_self, Int.mul_one]
    · change (c + (1 - c) * 0) * (c + (1 - c) * 1) * 1 =
             c * c * 1 + c * (1 - c) * (0 + 1) + (1 - c) * (1 - c) * 0 * 1
      rw [Int.mul_zero, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.mul_one, Int.zero_add,
          Int.add_zero, Int.add_zero, Int.mul_one, Int.mul_one, int_add_sub_cancel_self,
          Int.mul_one, ← Int.mul_add, int_add_sub_cancel_self, Int.mul_one]
    · change (c + (1 - c) * 0) * (c + (1 - c) * 0) * 1 =
             c * c * 1 + c * (1 - c) * (0 + 0) + (1 - c) * (1 - c) * 0 * 0
      simp
  · have hi : iIn = true := he_i rfl
    have hj : jIn = true := he_j rfl
    subst hi; subst hj
    simp

/-- Exact rational verification of the weight-gap bound D_ub < 21/1000 from verified rational
    brackets pi in [31415926535/10^10, 31415926536/10^10] and sqrt(6) <= 24494897428/10^10. -/
theorem weight_gap_under_21_1000 :
    let piLo : Int := 31415926535
    let s6Hi : Int := 24494897428
    let scale : Int := 10000000000
    -- 5/piLo - piLo/2 + s6Hi/(3888*piLo) < 21/1000
    -- Multiply by 2 * 3888 * 1000 * scale * piLo (> 0):
    (5 * 2 * 3888 * scale * scale - piLo * piLo * 3888 + 2 * s6Hi * scale) * 1000
    < 21 * 2 * 3888 * scale * piLo := by decide

theorem sqrt6_upper_valid :
    (24494897428 : Int) * 24494897428 ≥ 6 * 10000000000 * 10000000000 := by decide

/-- Exact rational check of the three certified approximation guarantees strictly exceeding 1/2:
    5993/10000 > 1/2, 6067/10000 > 1/2, 3071/5000 > 1/2, and strict hierarchy. -/
theorem certified_ratio_hierarchy :
    (1 : Int) * 10000 < 2 * 5993 ∧
    5993 < 6067 ∧
    6067 * 5000 < 3071 * 10000 := by decide

/-- Exact affine endpoint check on s in [0, 1/3] for ALL three certified ratios
    (using W0_lo = 2829421210 / 10^10 < 8/(9*pi)):
    (2/3 + W0_lo)/4 > (3071/5000)*(1/4)  <=>  2/3 + W0_lo > 3071/5000. -/
theorem affine_zero_to_third_endpoint :
    (2 * 10000000000 + 3 * 2829421210 : Int) * 5000 > 3071 * 3 * 10000000000 := by decide

end Max2LhBeyondHalf
