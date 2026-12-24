module

public import KatzTao.Record.Entropy
public import Mathlib.Tactic.ClearExcept

/-! Copy-certificate proof of E₃ (DFZ VIII, 109) and a polynomial step for every k ≥ 4.
The entropy masks read from low bit to high bit: A B C D R S T U (step: A B C D V).
The names r... in each arithmetic lemma are zero-based row numbers in the Shannon/copy
basis. We clear denominators in the 94-row base proof by multiplying by two. -/

@[expose] public section

noncomputable section
namespace C3b
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
universe u

variable {Ω α β γ δ : Type u}

/-- Expanded form of -k I(A;B) + (k+ℓ) I(A;B|C) + ℓ I(A;C|B) + I(B;C|A)
    + k I(A;B|D) + k I(C;D), with ℓ = k(k+1)/2 - 1. -/
def poly (k a b c ab ac bc abc ad bd abd cd : ℝ) : ℝ :=
  let l := k * (k + 1) / 2 - 1;
  -(k + 1) * a - (k + l) * b - l * c + (k + l + 1) * ab + (k + l + 1) * ac + (k + 2 * l) * bc -
    (k + 2 * l + 1) * abc + k * ad + k * bd - k * abd - k * cd

/-- The entropy polynomial evaluated on four observations. -/
def E (k : ℕ) (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :=
  poly k (ent P A) (ent P B) (ent P C) (ent P fun x => (A x, B x))
    (ent P fun x => (A x, C x)) (ent P fun x => (B x, C x)) (ent P fun x => (A x, B x, C x))
    (ent P fun x => (A x, D x)) (ent P fun x => (B x, D x)) (ent P fun x => (A x, B x, D x))
    (ent P fun x => (C x, D x))

lemma submod_join {P : FinProb Ω} {f : Ω → α} {g : Ω → β} {z : Ω → γ} {j : Ω → δ}
    (hf : Factors P z f) (hg : Factors P z g)
    (he : ∀ x ∈ P.supp, ∀ y ∈ P.supp, j x = j y ↔ f x = f y ∧ g x = g y) :
    0 ≤ ent P f + ent P g - ent P z - ent P j := by
  have e : ent P j = ent P (fun x => (f x, g x)) :=
    ent_eq_of_equiv fun x hx y hy => (he x hx y hy).trans (iff_of_eq (Prod.mk.injEq ..)).symm
  rw [e]
  exact ent_submod hf hg

private theorem baseSum (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
    h22 h23 h30 h31 h33 h34 h35 h36 h37 h38 h48 h49 h50 h51 h52 h53 h54 h55 h62 h63 h64 h65 h66 h67
    h68 h70 h71 h72 h73 h74 h75 h76 h77 h79 h80 h81 h82 h83 h85 h86 h87 h91 h95 h96 h97 h98 h99 h100
    h101 h102 h112 h113 h114 h115 h117 h118 h119 h127 h128 h129 h130 h132 h133 h136 h137 h138 h139
    h140 h141 h142 h143 h144 h145 h147 h148 h149 h150 h151 h152 h156 h157 h158 h159 h160 h162 h164
    h165 h176 h178 h182 h190 h191 h215 h223 h229 h245 h247 h255 : ℝ)
    (r0 : h54 + h15 - h6 - h63 = 0)
    (r3 : h50 - h11 = 0)
    (r4 : h48 - h9 = 0)
    (r6 : h36 - h12 = 0)
    (r7 : h34 - h10 = 0)
    (r9 : h22 - h7 = 0)
    (r10 : h20 - h5 = 0)
    (r11 : h18 - h3 = 0)
    (r12 : h16 - h1 = 0)
    (r13 : h85 + h63 - h21 - h127 = 0)
    (r14 : h85 - h23 = 0)
    (r16 : h81 - h19 = 0)
    (r17 : h80 - h18 = 0)
    (r19 : h68 - h6 = 0)
    (r20 : h65 - h3 = 0)
    (r21 : h64 - h2 = 0)
    (r22 : h147 + h127 - h19 - h255 = 0)
    (r23 : h147 - h83 = 0)
    (r25 : h145 - h81 = 0)
    (r26 : h144 - h80 = 0)
    (r28 : h130 - h66 = 0)
    (r29 : h129 - h65 = 0)
    (r30 : h128 - h64 = 0)
    (r65 : 0 ≤ h149 + h150 - h148 - h151)
    (r68 : 0 ≤ h137 + h138 - h136 - h139)
    (r84 : 0 ≤ h73 + h74 - h72 - h75)
    (r89 : 0 ≤ h53 + h54 - h52 - h55)
    (r137 : 0 ≤ h115 + h118 - h114 - h119)
    (r149 : 0 ≤ h67 + h70 - h66 - h71)
    (r153 : 0 ≤ h51 + h54 - h50 - h55)
    (r262 : 0 ≤ h129 + h144 - h128 - h145)
    (r270 : 0 ≤ h97 + h112 - h96 - h113)
    (r275 : 0 ≤ h71 + h86 - h70 - h87)
    (r284 : 0 ≤ h37 + h52 - h36 - h53)
    (r287 : 0 ≤ h15 + h30 - h14 - h31)
    (r292 : 0 ≤ h5 + h20 - h4 - h21)
    (r324 : 0 ≤ h133 + h164 - h132 - h165)
    (r333 : 0 ≤ h83 + h114 - h82 - h115)
    (r341 : 0 ≤ h67 + h98 - h66 - h99)
    (r343 : 0 ≤ h31 + h62 - h30 - h63)
    (r350 : 0 ≤ h17 + h48 - h16 - h49)
    (r357 : 0 ≤ h3 + h34 - h2 - h35)
    (r416 : 0 ≤ h13 + h76 - h12 - h77)
    (r455 : 0 ≤ h63 + h190 - h62 - h191)
    (r638 : 0 ≤ h162 + h176 - h160 - h178)
    (r639 : 0 ≤ h143 + h157 - h141 - h159)
    (r640 : 0 ≤ h142 + h156 - h140 - h158)
    (r653 : 0 ≤ h99 + h113 - h97 - h115)
    (r669 : 0 ≤ h35 + h49 - h33 - h51)
    (r788 : 0 ≤ h38 + h100 - h36 - h102)
    (r799 : 0 ≤ h15 + h77 - h13 - h79)
    (r804 : 0 ≤ h6 + h68 - h4 - h70)
    (r811 : 0 ≤ h119 + h245 - h117 - h247)
    (r864 : 0 ≤ h14 + h140 - h12 - h142)
    (r898 : 0 ≤ h148 + h152 - h144 - h156)
    (r918 : 0 ≤ h68 + h72 - h64 - h76)
    (r975 : 0 ≤ h79 + h91 - h75 - h95)
    (r979 : 0 ≤ h71 + h83 - h67 - h87)
    (r980 : 0 ≤ h70 + h82 - h66 - h86)
    (r1030 : 0 ≤ h132 + h160 - h128 - h164)
    (r1046 : 0 ≤ h68 + h96 - h64 - h100)
    (r1061 : 0 ≤ h5 + h33 - h1 - h37)
    (r1099 : 0 ≤ h55 + h115 - h51 - h119)
    (r1119 : 0 ≤ h15 + h75 - h11 - h79)
    (r1164 : 0 ≤ h54 + h178 - h50 - h182)
    (r1181 : 0 ≤ h21 + h145 - h17 - h149)
    (r1183 : 0 ≤ h15 + h139 - h11 - h143)
    (r1217 : 0 ≤ h141 + h149 - h133 - h157)
    (r1222 : 0 ≤ h136 + h144 - h128 - h152)
    (r1235 : 0 ≤ h75 + h83 - h67 - h91)
    (r1247 : 0 ≤ h15 + h23 - h7 - h31)
    (r1255 : 0 ≤ h223 + h247 - h215 - h255)
    (r1272 : 0 ≤ h158 + h182 - h150 - h190)
    (r1287 : 0 ≤ h95 + h119 - h87 - h127)
    (r1303 : 0 ≤ h31 + h55 - h23 - h63)
    (r1304 : 0 ≤ h30 + h54 - h22 - h62)
    (r1335 : 0 ≤ h159 + h215 - h151 - h223)
    (r1367 : 0 ≤ h31 + h87 - h23 - h95)
    (r1380 : 0 ≤ h10 + h66 - h2 - h74)
    (r1381 : 0 ≤ h9 + h65 - h1 - h73)
    (r1431 : 0 ≤ h31 + h151 - h23 - h159)
    (r1444 : 0 ≤ h10 + h130 - h2 - h138)
    (r1445 : 0 ≤ h9 + h129 - h1 - h137)
    (r1552 : 0 ≤ h54 + h102 - h38 - h118)
    (r1585 : 0 ≤ h117 + h229 - h101 - h245)
    (r1679 : 0 ≤ h55 + h87 - h23 - h119)
    (r1686 : 0 ≤ h48 + h80 - h16 - h112)
    (r1700 : 0 ≤ h34 + h66 - h2 - h98)
    (r1711 : 0 ≤ h119 + h215 - h87 - h247)
    (r1750 : 0 ≤ h48 + h144 - h16 - h176)
    (r1764 : 0 ≤ h34 + h130 - h2 - h162)
    (r1767 : 0 ≤ h127 + h191 - h63 - h255)
    (r1793 : 0 ≤ h101 + h165 - h37 - h229)
    (r1807 : 0 ≤ h87 + h151 - h23 - h215)
    : 0 ≤ 2 * poly 3 h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 := by
  unfold poly
  linear_combination
    20 * r0 - 4 * r3 + 4 * r4 - 4 * r6 + 4 * r7
     - 12 * r9 + 8 * r10 + 8 * r11 - 4 * r12 + 6 * r13
     - 6 * r14 - 4 * r16 + 8 * r17 + 4 * r19 + 8 * r20
     - 10 * r21 + 4 * r22 - 4 * r23 - 4 * r25 + 7 * r26
     + 2 * r28 + 7 * r29 - 8 * r30 + 1 * r65 + 1 * r68
     + 1 * r84 + 3 * r89 + 1 * r137 + 2 * r149 + 3 * r153
     + 6 * r262 + 1 * r270 + 1 * r275 + 3 * r284 + 1 * r287
     + 8 * r292 + 1 * r324 + 1 * r333 + 1 * r341 + 13 * r343
     + 2 * r350 + 2 * r357 + 1 * r416 + 1 * r455 + 1 * r638
     + 1 * r639 + 1 * r640 + 1 * r653 + 2 * r669 + 1 * r788
     + 1 * r799 + 2 * r804 + 1 * r811 + 1 * r864 + 1 * r898
     + 1 * r918 + 2 * r975 + 1 * r979 + 1 * r980 + 1 * r1030
     + 1 * r1046 + 2 * r1061 + 1 * r1099 + 1 * r1119 + 1 * r1164
     + 2 * r1181 + 1 * r1183 + 1 * r1217 + 1 * r1222 + 2 * r1235
     + 16 * r1247 + 3 * r1255 + 1 * r1272 + 3 * r1287 + 1 * r1303
     + 12 * r1304 + 3 * r1335 + 1 * r1367 + 1 * r1380 + 1 * r1381
     + 2 * r1431 + 1 * r1444 + 1 * r1445 + 1 * r1552 + 1 * r1585
     + 4 * r1679 + 1 * r1686 + 1 * r1700 + 2 * r1711 + 1 * r1750
     + 1 * r1764 + 1 * r1767 + 1 * r1793 + 2 * r1807

theorem e3_nonneg (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ E 3 P0 A B C D := by
  obtain ⟨P1, c1⟩ := exists_cond_copy P0 (fun x => (B x, C x))
  obtain ⟨P2, c2⟩ := exists_cond_copy P1 (fun x => (A x.1, C x.1, A x.2))
  obtain ⟨P3, c3⟩ := exists_cond_copy P2 (fun x => (A x.1.1, B x.1.1, A x.1.2))
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x, B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x, C x))
  let h6 := ent P0 (fun x => (B x, C x))
  let h7 := ent P0 (fun x => (A x, B x, C x))
  let h9 := ent P0 (fun x => (A x, D x))
  let h10 := ent P0 (fun x => (B x, D x))
  let h11 := ent P0 (fun x => (A x, B x, D x))
  let h12 := ent P0 (fun x => (C x, D x))
  let h13 := ent P0 (fun x => (A x, C x, D x))
  let h14 := ent P0 (fun x => (B x, C x, D x))
  let h15 := ent P0 (fun x => (A x, B x, C x, D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1, A x.2))
  let h18 := ent P1 (fun x => (B x.1, A x.2))
  let h19 := ent P1 (fun x => (A x.1, B x.1, A x.2))
  let h20 := ent P1 (fun x => (C x.1, A x.2))
  let h21 := ent P1 (fun x => (A x.1, C x.1, A x.2))
  let h22 := ent P1 (fun x => (B x.1, C x.1, A x.2))
  let h23 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2))
  let h30 := ent P1 (fun x => (B x.1, C x.1, D x.1, A x.2))
  let h31 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))
  let h33 := ent P1 (fun x => (A x.1, D x.2))
  let h34 := ent P1 (fun x => (B x.1, D x.2))
  let h35 := ent P1 (fun x => (A x.1, B x.1, D x.2))
  let h36 := ent P1 (fun x => (C x.1, D x.2))
  let h37 := ent P1 (fun x => (A x.1, C x.1, D x.2))
  let h38 := ent P1 (fun x => (B x.1, C x.1, D x.2))
  let h48 := ent P1 (fun x => (A x.2, D x.2))
  let h49 := ent P1 (fun x => (A x.1, A x.2, D x.2))
  let h50 := ent P1 (fun x => (B x.1, A x.2, D x.2))
  let h51 := ent P1 (fun x => (A x.1, B x.1, A x.2, D x.2))
  let h52 := ent P1 (fun x => (C x.1, A x.2, D x.2))
  let h53 := ent P1 (fun x => (A x.1, C x.1, A x.2, D x.2))
  let h54 := ent P1 (fun x => (B x.1, C x.1, A x.2, D x.2))
  let h55 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2, D x.2))
  let h62 := ent P1 (fun x => (B x.1, C x.1, D x.1, A x.2, D x.2))
  let h63 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2, D x.2))
  let h64 := ent P2 (fun x => (B x.2.1))
  let h65 := ent P2 (fun x => (A x.1.1, B x.2.1))
  let h66 := ent P2 (fun x => (B x.1.1, B x.2.1))
  let h67 := ent P2 (fun x => (A x.1.1, B x.1.1, B x.2.1))
  let h68 := ent P2 (fun x => (C x.1.1, B x.2.1))
  let h70 := ent P2 (fun x => (B x.1.1, C x.1.1, B x.2.1))
  let h71 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, B x.2.1))
  let h72 := ent P2 (fun x => (D x.1.1, B x.2.1))
  let h73 := ent P2 (fun x => (A x.1.1, D x.1.1, B x.2.1))
  let h74 := ent P2 (fun x => (B x.1.1, D x.1.1, B x.2.1))
  let h75 := ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1, B x.2.1))
  let h76 := ent P2 (fun x => (C x.1.1, D x.1.1, B x.2.1))
  let h77 := ent P2 (fun x => (A x.1.1, C x.1.1, D x.1.1, B x.2.1))
  let h79 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, B x.2.1))
  let h80 := ent P2 (fun x => (A x.1.2, B x.2.1))
  let h81 := ent P2 (fun x => (A x.1.1, A x.1.2, B x.2.1))
  let h82 := ent P2 (fun x => (B x.1.1, A x.1.2, B x.2.1))
  let h83 := ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1))
  let h85 := ent P2 (fun x => (A x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h86 := ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h87 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h91 := ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1, A x.1.2, B x.2.1))
  let h95 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, B x.2.1))
  let h96 := ent P2 (fun x => (D x.1.2, B x.2.1))
  let h97 := ent P2 (fun x => (A x.1.1, D x.1.2, B x.2.1))
  let h98 := ent P2 (fun x => (B x.1.1, D x.1.2, B x.2.1))
  let h99 := ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.2, B x.2.1))
  let h100 := ent P2 (fun x => (C x.1.1, D x.1.2, B x.2.1))
  let h101 := ent P2 (fun x => (A x.1.1, C x.1.1, D x.1.2, B x.2.1))
  let h102 := ent P2 (fun x => (B x.1.1, C x.1.1, D x.1.2, B x.2.1))
  let h112 := ent P2 (fun x => (A x.1.2, D x.1.2, B x.2.1))
  let h113 := ent P2 (fun x => (A x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h114 := ent P2 (fun x => (B x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h115 := ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h117 := ent P2 (fun x => (A x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h118 := ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h119 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h127 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h128 := ent P3 (fun x => (B x.2.2.1))
  let h129 := ent P3 (fun x => (A x.1.1.1, B x.2.2.1))
  let h130 := ent P3 (fun x => (B x.1.1.1, B x.2.2.1))
  let h132 := ent P3 (fun x => (C x.1.1.1, B x.2.2.1))
  let h133 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, B x.2.2.1))
  let h136 := ent P3 (fun x => (D x.1.1.1, B x.2.2.1))
  let h137 := ent P3 (fun x => (A x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h138 := ent P3 (fun x => (B x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h139 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h140 := ent P3 (fun x => (C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h141 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h142 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h143 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h144 := ent P3 (fun x => (A x.1.1.2, B x.2.2.1))
  let h145 := ent P3 (fun x => (A x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h147 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h148 := ent P3 (fun x => (C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h149 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h150 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h151 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h152 := ent P3 (fun x => (D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h156 := ent P3 (fun x => (C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h157 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h158 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h159 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h160 := ent P3 (fun x => (D x.1.1.2, B x.2.2.1))
  let h162 := ent P3 (fun x => (B x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h164 := ent P3 (fun x => (C x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h165 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h176 := ent P3 (fun x => (A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h178 := ent P3 (fun x => (B x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h182 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h190 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h191 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.2.2.1))
  let h215 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.1.2.1, B x.2.2.1))
  let h223 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.1.2.1,
      B x.2.2.1))
  let h229 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.2, B x.1.2.1, B x.2.2.1))
  let h245 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.1.2.1, B x.2.2.1))
  let h247 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.1.2.1,
      B x.2.2.1))
  let h255 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1, B x.2.2.1))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := Eq.trans (c1.entL (fun x => (A x))) (rfl)
  have e1_2 : ent P2 (fun x => (A x.1.1)) = h1 := Eq.trans (c2.entL (fun x => (A x.1)))
      (Eq.trans (c1.entL (fun x => (A x))) (rfl))
  have e1_3 : ent P3 (fun x => (A x.1.1.1)) = h1 := Eq.trans (c3.entL (fun x => (A x.1.1)))
      (Eq.trans (c2.entL (fun x => (A x.1))) (Eq.trans (c1.entL (fun x => (A x))) (rfl)))
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := Eq.trans (c1.entL (fun x => (B x))) (rfl)
  have e2_2 : ent P2 (fun x => (B x.1.1)) = h2 := Eq.trans (c2.entL (fun x => (B x.1)))
      (Eq.trans (c1.entL (fun x => (B x))) (rfl))
  have e2_3 : ent P3 (fun x => (B x.1.1.1)) = h2 := Eq.trans (c3.entL (fun x => (B x.1.1)))
      (Eq.trans (c2.entL (fun x => (B x.1))) (Eq.trans (c1.entL (fun x => (B x))) (rfl)))
  have e3_1 : ent P1 (fun x => (A x.1, B x.1)) = h3 := Eq.trans (c1.entL (fun x => (A x, B x)))
      (rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := Eq.trans (c1.entL (fun x => (C x))) (rfl)
  have e4_2 : ent P2 (fun x => (C x.1.1)) = h4 := Eq.trans (c2.entL (fun x => (C x.1)))
      (Eq.trans (c1.entL (fun x => (C x))) (rfl))
  have e5_1 : ent P1 (fun x => (A x.1, C x.1)) = h5 := Eq.trans (c1.entL (fun x => (A x, C x)))
      (rfl)
  have e6_2 : ent P2 (fun x => (B x.1.1, C x.1.1)) = h6 := Eq.trans (c2.entL (fun x => (B x.1,
      C x.1))) (Eq.trans (c1.entL (fun x => (B x, C x))) (rfl))
  have e7_1 : ent P1 (fun x => (A x.1, B x.1, C x.1)) = h7 := Eq.trans (c1.entL (fun x => (A x, B x,
      C x))) (rfl)
  have e9_2 : ent P2 (fun x => (A x.1.1, D x.1.1)) = h9 := Eq.trans (c2.entL (fun x => (A x.1,
      D x.1))) (Eq.trans (c1.entL (fun x => (A x, D x))) (rfl))
  have e9_3 : ent P3 (fun x => (A x.1.1.1, D x.1.1.1)) = h9 := Eq.trans (c3.entL (fun x => (A x.1.1,
      D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x,
      D x))) (rfl)))
  have e10_2 : ent P2 (fun x => (B x.1.1, D x.1.1)) = h10 := Eq.trans (c2.entL (fun x => (B x.1,
      D x.1))) (Eq.trans (c1.entL (fun x => (B x, D x))) (rfl))
  have e10_3 : ent P3 (fun x => (B x.1.1.1, D x.1.1.1)) = h10 := Eq.trans (c3.entL (fun x =>
      (B x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1, D x.1)))
      (Eq.trans (c1.entL (fun x => (B x, D x))) (rfl)))
  have e11_2 : ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1)) = h11 := Eq.trans (c2.entL (fun x =>
      (A x.1, B x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x, B x, D x))) (rfl))
  have e11_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, D x.1.1.1)) = h11 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1,
      B x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x, B x, D x))) (rfl)))
  have e12_2 : ent P2 (fun x => (C x.1.1, D x.1.1)) = h12 := Eq.trans (c2.entL (fun x => (C x.1,
      D x.1))) (Eq.trans (c1.entL (fun x => (C x, D x))) (rfl))
  have e12_3 : ent P3 (fun x => (C x.1.1.1, D x.1.1.1)) = h12 := Eq.trans (c3.entL (fun x =>
      (C x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (C x.1, D x.1)))
      (Eq.trans (c1.entL (fun x => (C x, D x))) (rfl)))
  have e13_2 : ent P2 (fun x => (A x.1.1, C x.1.1, D x.1.1)) = h13 := Eq.trans (c2.entL (fun x =>
      (A x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x, C x, D x))) (rfl))
  have e14_1 : ent P1 (fun x => (B x.1, C x.1, D x.1)) = h14 := Eq.trans (c1.entL (fun x => (B x,
      C x, D x))) (rfl)
  have e14_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1)) = h14 :=
      Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1,
      C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (B x, C x, D x))) (rfl)))
  have e15_1 : ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1)) = h15 := Eq.trans (c1.entL (fun x =>
      (A x, B x, C x, D x))) (rfl)
  have e15_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1)) = h15 :=
      Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x,
      B x, C x, D x))) (rfl))
  have e15_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1)) = h15 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1)))
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x,
      B x, C x, D x))) (rfl)))
  have e16_2 : ent P2 (fun x => (A x.1.2)) = h16 := Eq.trans (c2.entL (fun x => (A x.2))) (rfl)
  have e16_3 : ent P3 (fun x => (A x.1.1.2)) = h16 := Eq.trans (c3.entL (fun x => (A x.1.2)))
      (Eq.trans (c2.entL (fun x => (A x.2))) (rfl))
  have e17_3 : ent P3 (fun x => (A x.1.1.1, A x.1.1.2)) = h17 := Eq.trans (c3.entL (fun x =>
      (A x.1.1, A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1, A x.2))) (rfl))
  have e21_3 : ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2)) = h21 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, C x.1.1, A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,
      C x.1, A x.2))) (rfl))
  have e23_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2)) = h23 :=
      Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, A x.2))) (rfl)
  have e23_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2)) = h23 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2)))
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, A x.2))) (rfl))
  have e31_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2)) = h31 :=
      Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))) (rfl)
  have e31_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2)) = h31 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2)))
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))) (rfl))
  have e34_2 : ent P2 (fun x => (B x.1.1, D x.1.2)) = h34 := Eq.trans (c2.entL (fun x => (B x.1,
      D x.2))) (rfl)
  have e34_3 : ent P3 (fun x => (B x.1.1.1, D x.1.1.2)) = h34 := Eq.trans (c3.entL (fun x =>
      (B x.1.1, D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1, D x.2))) (rfl))
  have e36_2 : ent P2 (fun x => (C x.1.1, D x.1.2)) = h36 := Eq.trans (c2.entL (fun x => (C x.1,
      D x.2))) (rfl)
  have e37_3 : ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.2)) = h37 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, C x.1.1, D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1,
      C x.1, D x.2))) (rfl))
  have e38_2 : ent P2 (fun x => (B x.1.1, C x.1.1, D x.1.2)) = h38 := Eq.trans (c2.entL (fun x =>
      (B x.1, C x.1, D x.2))) (rfl)
  have e48_2 : ent P2 (fun x => (A x.1.2, D x.1.2)) = h48 := Eq.trans (c2.entL (fun x => (A x.2,
      D x.2))) (rfl)
  have e48_3 : ent P3 (fun x => (A x.1.1.2, D x.1.1.2)) = h48 := Eq.trans (c3.entL (fun x =>
      (A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.2, D x.2))) (rfl))
  have e50_3 : ent P3 (fun x => (B x.1.1.1, A x.1.1.2, D x.1.1.2)) = h50 :=
      Eq.trans (c3.entL (fun x => (B x.1.1, A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1,
      A x.2, D x.2))) (rfl))
  have e51_2 : ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, D x.1.2)) = h51 :=
      Eq.trans (c2.entL (fun x => (A x.1, B x.1, A x.2, D x.2))) (rfl)
  have e54_2 : ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2)) = h54 :=
      Eq.trans (c2.entL (fun x => (B x.1, C x.1, A x.2, D x.2))) (rfl)
  have e54_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2)) = h54 :=
      Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2)))
      (Eq.trans (c2.entL (fun x => (B x.1, C x.1, A x.2, D x.2))) (rfl))
  have e55_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, D x.1.2)) = h55 :=
      Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, A x.2, D x.2))) (rfl)
  have e62_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2)) = h62 :=
      Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2)))
      (Eq.trans (c2.entL (fun x => (B x.1, C x.1, D x.1, A x.2, D x.2))) (rfl))
  have e63_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2,
      D x.1.1.2)) = h63 := Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2,
      D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2, D x.2))) (rfl))
  have e87_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.1.2.1)) = h87 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, B x.2.1))) (rfl)
  have e101_3 : ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.2, B x.1.2.1)) = h101 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, C x.1.1, D x.1.2, B x.2.1))) (rfl)
  have e117_3 : ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.1.2.1)) = h117 :=
      Eq.trans (c3.entL (fun x => (A x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))) (rfl)
  have e119_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1)) = h119 := Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2,
      D x.1.2, B x.2.1))) (rfl)
  have e127_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1)) = h127 := Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1,
      A x.1.2, D x.1.2, B x.2.1))) (rfl)
  have r0 : h54 + h15 - h6 - h63 = 0 := by
    have H := c1.ci (f := (fun x => (A x, B x, C x, D x))) (g := (fun x => (A x, B x, C x, D x)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h54 = ent P0 (fun x => (A x, B x, C x, D x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x, B x, C x, D x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h63 = ent P1 (fun x => ((A x.1, B x.1, C x.1, D x.1), (A x.2, B x.2, C x.2,
        D x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r3 : h50 - h11 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, D x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h48 - h9 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, D x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r6 : h36 - h12 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (C x, D x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r7 : h34 - h10 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (B x, D x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r9 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r10 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r11 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r12 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r13 : h85 + h63 - h21 - h127 = 0 := by
    have H := c2.ci (f := (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2, D x.2))) (g := (fun x =>
        (A x.1, B x.1, C x.1, A x.2)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h85 = ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2)) := by
      refine Eq.trans ?_ (c2.entR (fun x => (A x.1, B x.1, C x.1, A x.2)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h127 = ent P2 (fun x => ((A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2),
        (A x.2.1, B x.2.1, C x.2.1, A x.2.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r14 : h85 - h23 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1, C x.1, A x.2))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r16 : h81 - h19 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1, A x.2))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r17 : h80 - h18 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1, A x.2))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r19 : h68 - h6 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1, C x.1))) (Eq.trans (c1.entL (fun x =>
        (B x, C x))) (rfl)))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r20 : h65 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1))) (Eq.trans (c1.entL (fun x =>
        (A x, B x))) (rfl)))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r21 : h64 - h2 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1))) (Eq.trans (c1.entL (fun x => (B x)))
        (rfl)))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r22 : h147 + h127 - h19 - h255 = 0 := by
    have H := c3.ci (f := (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2,
        B x.2.1))) (g := (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h147 = ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)) := by
      refine Eq.trans ?_ (c3.entR (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h255 = ent P3 (fun x => ((A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2,
        D x.1.1.2, B x.1.2.1), (A x.2.1.1, B x.2.1.1, A x.2.1.2, B x.2.2.1))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hz : ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2)) = h19 := c2.entL (fun x => (A x.1,
        B x.1, A x.2))
    rw [hz] at H
    rw [hg, hj, add_comm]; exact H
  have r23 : h147 - h83 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r25 : h145 - h81 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, A x.1.2, B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r26 : h144 - h80 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.2, B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r28 : h130 - h66 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.1.1, B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r29 : h129 - h65 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r30 : h128 - h64 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.2.1))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r65 : 0 ≤ h149 + h150 - h148 - h151 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r68 : 0 ≤ h137 + h138 - h136 - h139 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r84 : 0 ≤ h73 + h74 - h72 - h75 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r89 : 0 ≤ h53 + h54 - h52 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r137 : 0 ≤ h115 + h118 - h114 - h119 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r149 : 0 ≤ h67 + h70 - h66 - h71 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r153 : 0 ≤ h51 + h54 - h50 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r262 : 0 ≤ h129 + h144 - h128 - h145 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r270 : 0 ≤ h97 + h112 - h96 - h113 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r275 : 0 ≤ h71 + h86 - h70 - h87 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r284 : 0 ≤ h37 + h52 - h36 - h53 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r287 : 0 ≤ h15 + h30 - h14 - h31 := by
    rw [← e15_1, ← e14_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r292 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r324 : 0 ≤ h133 + h164 - h132 - h165 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r333 : 0 ≤ h83 + h114 - h82 - h115 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r341 : 0 ≤ h67 + h98 - h66 - h99 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r343 : 0 ≤ h31 + h62 - h30 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r350 : 0 ≤ h17 + h48 - h16 - h49 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r357 : 0 ≤ h3 + h34 - h2 - h35 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r416 : 0 ≤ h13 + h76 - h12 - h77 := by
    rw [← e13_2, ← e12_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r455 : 0 ≤ h63 + h190 - h62 - h191 := by
    rw [← e63_3, ← e62_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r638 : 0 ≤ h162 + h176 - h160 - h178 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r639 : 0 ≤ h143 + h157 - h141 - h159 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r640 : 0 ≤ h142 + h156 - h140 - h158 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r653 : 0 ≤ h99 + h113 - h97 - h115 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r669 : 0 ≤ h35 + h49 - h33 - h51 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r788 : 0 ≤ h38 + h100 - h36 - h102 := by
    rw [← e38_2, ← e36_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r799 : 0 ≤ h15 + h77 - h13 - h79 := by
    rw [← e15_2, ← e13_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r804 : 0 ≤ h6 + h68 - h4 - h70 := by
    rw [← e6_2, ← e4_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r811 : 0 ≤ h119 + h245 - h117 - h247 := by
    rw [← e119_3, ← e117_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r864 : 0 ≤ h14 + h140 - h12 - h142 := by
    rw [← e14_3, ← e12_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r898 : 0 ≤ h148 + h152 - h144 - h156 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r918 : 0 ≤ h68 + h72 - h64 - h76 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r975 : 0 ≤ h79 + h91 - h75 - h95 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r979 : 0 ≤ h71 + h83 - h67 - h87 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r980 : 0 ≤ h70 + h82 - h66 - h86 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1030 : 0 ≤ h132 + h160 - h128 - h164 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1046 : 0 ≤ h68 + h96 - h64 - h100 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1061 : 0 ≤ h5 + h33 - h1 - h37 := by
    rw [← e5_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1099 : 0 ≤ h55 + h115 - h51 - h119 := by
    rw [← e55_2, ← e51_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1119 : 0 ≤ h15 + h75 - h11 - h79 := by
    rw [← e15_2, ← e11_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1164 : 0 ≤ h54 + h178 - h50 - h182 := by
    rw [← e54_3, ← e50_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1181 : 0 ≤ h21 + h145 - h17 - h149 := by
    rw [← e21_3, ← e17_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1183 : 0 ≤ h15 + h139 - h11 - h143 := by
    rw [← e15_3, ← e11_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1217 : 0 ≤ h141 + h149 - h133 - h157 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1222 : 0 ≤ h136 + h144 - h128 - h152 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1235 : 0 ≤ h75 + h83 - h67 - h91 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1247 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1255 : 0 ≤ h223 + h247 - h215 - h255 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1272 : 0 ≤ h158 + h182 - h150 - h190 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1287 : 0 ≤ h95 + h119 - h87 - h127 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1303 : 0 ≤ h31 + h55 - h23 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1304 : 0 ≤ h30 + h54 - h22 - h62 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1335 : 0 ≤ h159 + h215 - h151 - h223 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1367 : 0 ≤ h31 + h87 - h23 - h95 := by
    rw [← e31_2, ← e23_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1380 : 0 ≤ h10 + h66 - h2 - h74 := by
    rw [← e10_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1381 : 0 ≤ h9 + h65 - h1 - h73 := by
    rw [← e9_2, ← e1_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1431 : 0 ≤ h31 + h151 - h23 - h159 := by
    rw [← e31_3, ← e23_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1444 : 0 ≤ h10 + h130 - h2 - h138 := by
    rw [← e10_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1445 : 0 ≤ h9 + h129 - h1 - h137 := by
    rw [← e9_3, ← e1_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1552 : 0 ≤ h54 + h102 - h38 - h118 := by
    rw [← e54_2, ← e38_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1585 : 0 ≤ h117 + h229 - h101 - h245 := by
    rw [← e117_3, ← e101_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1679 : 0 ≤ h55 + h87 - h23 - h119 := by
    rw [← e55_2, ← e23_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1686 : 0 ≤ h48 + h80 - h16 - h112 := by
    rw [← e48_2, ← e16_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1700 : 0 ≤ h34 + h66 - h2 - h98 := by
    rw [← e34_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1711 : 0 ≤ h119 + h215 - h87 - h247 := by
    rw [← e119_3, ← e87_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1750 : 0 ≤ h48 + h144 - h16 - h176 := by
    rw [← e48_3, ← e16_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1764 : 0 ≤ h34 + h130 - h2 - h162 := by
    rw [← e34_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1767 : 0 ≤ h127 + h191 - h63 - h255 := by
    rw [← e127_3, ← e63_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1793 : 0 ≤ h101 + h165 - h37 - h229 := by
    rw [← e101_3, ← e37_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1807 : 0 ≤ h87 + h151 - h23 - h215 := by
    rw [← e87_3, ← e23_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have result := baseSum h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h30 h31 h33 h34 h35 h36 h37 h38 h48 h49 h50 h51 h52 h53 h54 h55 h62 h63 h64 h65 h66 h67
      h68 h70 h71 h72 h73 h74 h75 h76 h77 h79 h80 h81 h82 h83 h85 h86 h87 h91 h95 h96 h97 h98 h99
      h100 h101 h102 h112 h113 h114 h115 h117 h118 h119 h127 h128 h129 h130 h132 h133 h136 h137 h138
      h139 h140 h141 h142 h143 h144 h145 h147 h148 h149 h150 h151 h152 h156 h157 h158 h159 h160 h162
      h164 h165 h176 h178 h182 h190 h191 h215 h223 h229 h245 h247 h255
    r0 r3 r4 r6 r7 r9 r10 r11 r12 r13 r14 r16 r17 r19 r20 r21 r22 r23 r25 r26 r28 r29 r30 r65 r68
        r84 r89 r137 r149 r153 r262 r270 r275 r284 r287 r292 r324 r333 r341 r343 r350 r357 r416 r455
        r638 r639 r640 r653 r669 r788 r799 r804 r811 r864 r898 r918 r975 r979 r980 r1030 r1046 r1061
        r1099 r1119 r1164 r1181 r1183 r1217 r1222 r1235 r1247 r1255 r1272 r1287 r1303 r1304 r1335
        r1367 r1380 r1381 r1431 r1444 r1445 r1552 r1585 r1679 r1686 r1700 r1711 r1750 r1764 r1767
        r1793 r1807
  exact nonneg_of_mul_nonneg_right result (by norm_num : (0 : ℝ) < 2)

private theorem stepSum (x : ℝ) (hx : 4 ≤ x) (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h31 : ℝ)
    (r0 : h22 + h15 - h6 - h31 = 0)
    (r1 : h22 - h7 = 0)
    (r2 : h20 - h5 = 0)
    (r3 : h18 - h3 = 0)
    (r4 : h16 - h1 = 0)
    (r11 : 0 ≤ h25 + h26 - h24 - h27)
    (r35 : 0 ≤ h13 + h28 - h12 - h29)
    (r39 : 0 ≤ h5 + h20 - h4 - h21)
    (r40 : 0 ≤ h3 + h18 - h2 - h19)
    (r58 : 0 ≤ h15 + h29 - h13 - h31)
    (r69 : 0 ≤ h20 + h24 - h16 - h28)
    (r74 : 0 ≤ h15 + h27 - h11 - h31)
    (r82 : 0 ≤ h15 + h23 - h7 - h31)
    (r87 : 0 ≤ h10 + h18 - h2 - h26)
    (r88 : 0 ≤ h9 + h17 - h1 - h25)
    : 0 ≤ poly x h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 - poly (x - 1) h17 h18 h20 h19 h21 h22 h23 h25
        h26 h27 h28 := by
  unfold poly
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ x * (x + 1) / 2 - 1 := by nlinarith
  have h3 : 0 ≤ x * x - 2 := by nlinarith
  linear_combination
    (x * x + 2 * x - 2) * r0 - (2 * x + 1) * r1 + (x + 1) * r2 + (x + 1) * r3 - 1 * r4
     + 1 * r11 + x * r35 + (x * (x + 1) / 2 - 1) * r39 + (x * (x + 1) / 2 - 1) * r40 + x * r58
     + 1 * r69 + x * r74 + (x * x - 2) * r82 + x * r87 + x * r88

theorem ek_step (k : ℕ) (hk : 4 ≤ k) (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (D : Ω → δ) :
    ∃ P1 : FinProb (Ω × Ω), Copy P0 (fun x => (B x, C x)) P1 ∧
      E (k - 1) P1 (fun x => (A x.1, A x.2)) (fun x => (B x.1, A x.2))
        (fun x => (C x.1, A x.2)) (fun x => D x.1) ≤ E k P0 A B C D := by
  obtain ⟨P1, c1⟩ := exists_cond_copy P0 (fun x => (B x, C x))
  refine ⟨P1, c1, ?_⟩
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x, B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x, C x))
  let h6 := ent P0 (fun x => (B x, C x))
  let h7 := ent P0 (fun x => (A x, B x, C x))
  let h9 := ent P0 (fun x => (A x, D x))
  let h10 := ent P0 (fun x => (B x, D x))
  let h11 := ent P0 (fun x => (A x, B x, D x))
  let h12 := ent P0 (fun x => (C x, D x))
  let h13 := ent P0 (fun x => (A x, C x, D x))
  let h15 := ent P0 (fun x => (A x, B x, C x, D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1, A x.2))
  let h18 := ent P1 (fun x => (B x.1, A x.2))
  let h19 := ent P1 (fun x => (A x.1, B x.1, A x.2))
  let h20 := ent P1 (fun x => (C x.1, A x.2))
  let h21 := ent P1 (fun x => (A x.1, C x.1, A x.2))
  let h22 := ent P1 (fun x => (B x.1, C x.1, A x.2))
  let h23 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2))
  let h24 := ent P1 (fun x => (D x.1, A x.2))
  let h25 := ent P1 (fun x => (A x.1, D x.1, A x.2))
  let h26 := ent P1 (fun x => (B x.1, D x.1, A x.2))
  let h27 := ent P1 (fun x => (A x.1, B x.1, D x.1, A x.2))
  let h28 := ent P1 (fun x => (C x.1, D x.1, A x.2))
  let h29 := ent P1 (fun x => (A x.1, C x.1, D x.1, A x.2))
  let h31 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := Eq.trans (c1.entL (fun x => (A x))) (rfl)
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := Eq.trans (c1.entL (fun x => (B x))) (rfl)
  have e3_1 : ent P1 (fun x => (A x.1, B x.1)) = h3 := Eq.trans (c1.entL (fun x => (A x, B x)))
      (rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := Eq.trans (c1.entL (fun x => (C x))) (rfl)
  have e5_1 : ent P1 (fun x => (A x.1, C x.1)) = h5 := Eq.trans (c1.entL (fun x => (A x, C x)))
      (rfl)
  have e7_1 : ent P1 (fun x => (A x.1, B x.1, C x.1)) = h7 := Eq.trans (c1.entL (fun x => (A x, B x,
      C x))) (rfl)
  have e9_1 : ent P1 (fun x => (A x.1, D x.1)) = h9 := Eq.trans (c1.entL (fun x => (A x, D x)))
      (rfl)
  have e10_1 : ent P1 (fun x => (B x.1, D x.1)) = h10 := Eq.trans (c1.entL (fun x => (B x, D x)))
      (rfl)
  have e11_1 : ent P1 (fun x => (A x.1, B x.1, D x.1)) = h11 := Eq.trans (c1.entL (fun x => (A x,
      B x, D x))) (rfl)
  have e12_1 : ent P1 (fun x => (C x.1, D x.1)) = h12 := Eq.trans (c1.entL (fun x => (C x, D x)))
      (rfl)
  have e13_1 : ent P1 (fun x => (A x.1, C x.1, D x.1)) = h13 := Eq.trans (c1.entL (fun x => (A x,
      C x, D x))) (rfl)
  have e15_1 : ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1)) = h15 := Eq.trans (c1.entL (fun x =>
      (A x, B x, C x, D x))) (rfl)
  have r0 : h22 + h15 - h6 - h31 = 0 := by
    have H := c1.ci (f := (fun x => (A x, B x, C x, D x))) (g := (fun x => (A x, B x, C x)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h22 = ent P0 (fun x => (A x, B x, C x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x, B x, C x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h31 = ent P1 (fun x => ((A x.1, B x.1, C x.1, D x.1), (A x.2, B x.2, C x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r1 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r2 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r3 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r11 : 0 ≤ h25 + h26 - h24 - h27 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r35 : 0 ≤ h13 + h28 - h12 - h29 := by
    rw [← e13_1, ← e12_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r39 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r40 : 0 ≤ h3 + h18 - h2 - h19 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r58 : 0 ≤ h15 + h29 - h13 - h31 := by
    rw [← e15_1, ← e13_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r69 : 0 ≤ h20 + h24 - h16 - h28 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r74 : 0 ≤ h15 + h27 - h11 - h31 := by
    rw [← e15_1, ← e11_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r82 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r87 : 0 ≤ h10 + h18 - h2 - h26 := by
    rw [← e10_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r88 : 0 ≤ h9 + h17 - h1 - h25 := by
    rw [← e9_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have result := stepSum k (by exact_mod_cast hk) h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16
      h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h31
    r0 r1 r2 r3 r4 r11 r35 r39 r40 r58 r69 r74 r82 r87 r88
  have f1 : ent P1 (fun x => ((A x.1, A x.2))) = h17 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f2 : ent P1 (fun x => ((B x.1, A x.2))) = h18 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f4 : ent P1 (fun x => ((C x.1, A x.2))) = h20 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f3 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2))) = h19 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f5 : ent P1 (fun x => ((A x.1, A x.2), (C x.1, A x.2))) = h21 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f6 : ent P1 (fun x => ((B x.1, A x.2), (C x.1, A x.2))) = h22 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f7 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2), (C x.1, A x.2))) = h23 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f9 : ent P1 (fun x => ((A x.1, A x.2), D x.1)) = h25 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f10 : ent P1 (fun x => ((B x.1, A x.2), D x.1)) = h26 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f11 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2), D x.1)) = h27 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f12 : ent P1 (fun x => ((C x.1, A x.2), D x.1)) = h28 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  unfold E
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, f1, f2, f4, f3, f5, f6, f7, f9, f10, f11, f12]
  exact sub_nonneg.mp result

theorem ek_nonneg (k : ℕ) (hk : 3 ≤ k) (P : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (D : Ω → δ) : 0 ≤ E k P A B C D := by
  induction k, hk using Nat.le_induction generalizing Ω α β γ P A B C D with
  | base => exact e3_nonneg P A B C D
  | succ k hk ih =>
    obtain ⟨Q, _, h⟩ := ek_step (k + 1) (by omega) P A B C D
    exact (ih Q _ _ _ _).trans h

theorem e40_nonneg (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ E 40 P A B C D := ek_nonneg 40 (by decide) P A B C D

end C3b
