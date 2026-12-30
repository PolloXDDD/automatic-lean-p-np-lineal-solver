module

public import Mathlib
public import Mathlib.Computability.Encoding
import Mathlib.Data.Set.Finite.Range

/-!
# SAT en tiempo determinista 2*n + 10

La entrada matemática es una fórmula CNF. La máquina recibe su codificación
en una sola cinta. La codificación y la medida de tamaño se fijan antes
de cuantificar sobre las máquinas.
-/

set_option autoImplicit false

@[expose] public section

namespace Mumup

/-! ## Sintaxis y semántica -/

/-- El índice identifica la variable. El signo positivo representa la variable
misma y el negativo, su negación. -/
structure Literal where
  index : ℕ
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Literal
abbrev CNF := List Clause
abbrev Assignment := ℕ → Bool

def Literal.eval (v : Assignment) (l : Literal) : Bool :=
  if l.positive then v l.index else !(v l.index)

/-- Disyunción de los literales. La cláusula vacía vale falso. -/
def evalClause (v : Assignment) (c : Clause) : Bool :=
  c.any (Literal.eval v)

/-- Conjunción de las cláusulas. La fórmula vacía vale verdadero. -/
def evalCNF (v : Assignment) (F : CNF) : Bool :=
  F.all (evalClause v)

def Satisfiable (F : CNF) : Prop :=
  ∃ v : Assignment, evalCNF v F = true

def SAT : Set CNF := { F | Satisfiable F }

/-- Cada posición cuenta una vez, incluso si el literal está repetido. -/
def literalCount (F : CNF) : ℕ :=
  (F.map List.length).sum

/-! ## Codificación fija sobre cinco símbolos

Cada literal comienza con un signo. Le siguen los bits de `index + 1`,
del menos al más significativo. Así el índice cero también usa un bit.
El siguiente signo o cierre de cláusula delimita el número. Cada cláusula,
incluso si está vacía, lleva su propio cierre. La fórmula vacía da la palabra
vacía. El blanco de la cinta es ajeno al alfabeto de entrada.
-/

inductive Token where
  | sign (positive : Bool)
  | digit (bit : Bool)
  | endClause
  deriving DecidableEq, Fintype, Repr

abbrev Word := List Token

def encodeLiteral (l : Literal) : Word :=
  .sign l.positive :: (l.index + 1).bits.map Token.digit

def encodeClause : Clause → Word
  | [] => [.endClause]
  | l :: c => encodeLiteral l ++ encodeClause c

def encode : CNF → Word
  | [] => []
  | c :: F => encodeClause c ++ encode F

/-- La lectura de derecha a izquierda acumula un número y las cláusulas
ya leídas. Un cierre inicia una cláusula y un signo completa un literal. -/
def readToken : Token → ℕ × CNF → ℕ × CNF
  | .digit b, (m, F) => (Nat.bit b m, F)
  | .sign p, (m, F) => (0, F.modifyHead (⟨m - 1, p⟩ :: ·))
  | .endClause, (_, F) => (0, [] :: F)

/-- La comprobación final descarta exactamente las palabras no canónicas.
Esta función describe el formato y no forma parte de la máquina. -/
def decode (w : Word) : Option CNF :=
  let F := (w.foldr readToken (0, [])).2
  if encode F = w then some F else none

private theorem read_bits (m : ℕ) (F : CNF) :
    (m.bits.map Token.digit).foldr readToken (0, F) = (m, F) := by
  induction m using Nat.binaryRec' with
  | zero => simp [Nat.zero_bits]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, List.map_cons, List.foldr_cons, ih]
    rfl

private theorem read_clause (c : Clause) (F : CNF) :
    (encodeClause c).foldr readToken (0, F) = (0, c :: F) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [encodeClause, List.foldr_append, ih, encodeLiteral, List.foldr_cons, read_bits]
    rfl

@[simp] theorem decode_encode (F : CNF) : decode (encode F) = some F := by
  have h : (encode F).foldr readToken (0, []) = (0, F) := by
    induction F with
    | nil => rfl
    | cons c F ih => rw [encode, List.foldr_append, ih, read_clause]
  simp [decode, h]

theorem decode_eq_some_iff (w : Word) (F : CNF) :
    decode w = some F ↔ encode F = w := by
  constructor
  · simp only [decode]
    split
    · intro h
      cases h
      assumption
    · simp
  · rintro rfl
    exact decode_encode F

/-- La codificación satisface la interfaz de Mathlib. -/
def cnfEncoding : Computability.Encoding CNF Token where
  encode := encode
  decode := decode
  decode_encode := decode_encode

theorem encode_injective : Function.Injective encode :=
  cnfEncoding.encode_injective

/-! ## Ocurrencias y longitud de la palabra

Hay un signo por ocurrencia y un cierre por cláusula. Los bits de cada
identificador se cuentan cada vez que aparece. Con un mismo número de
ocurrencias, la longitud puede crecer sin límite al variar los índices
o el número de cláusulas vacías. La cota temporal se aplica al recuento
de ocurrencias. La máquina recibe solo los símbolos de la palabra.

Por ejemplo, una única cláusula con un literal de índice 0 ocupa 3 símbolos.
Con índice 7 ocupa 6 símbolos. En ambos casos `n = 1` y la cota es 12 pasos.
-/

def identifierBits (c : Clause) : ℕ :=
  (c.map fun l => (l.index + 1).size).sum

private theorem encodeClause_length (c : Clause) :
    (encodeClause c).length = 1 + c.length + identifierBits c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [identifierBits, List.map_cons, List.sum_cons] at ih ⊢
    rw [encodeClause, List.length_append, ih, encodeLiteral, List.length_cons,
      List.length_map, Nat.size_eq_bits_len, List.length_cons]
    omega

theorem encode_length (F : CNF) :
    (encode F).length = literalCount F + F.length + (F.map identifierBits).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [literalCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [encode, List.length_append, encodeClause_length, ih, List.length_cons]
    omega

/-! ## Máquina de Turing determinista multicinta

Una transición lee simultáneamente un símbolo por cinta. Decide el nuevo
estado, un símbolo a escribir por cinta y un movimiento por cabezal.
Las cintas son bidireccionales y todas permiten lectura y escritura.
-/

inductive Move where
  | left | stay | right
  deriving DecidableEq, Fintype, Repr

def Move.offset : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Cada estado tiene exactamente una etiqueta. Puede haber varios estados
de aceptación y varios de rechazo. -/
inductive Status where
  | running | accept | reject
  deriving DecidableEq, Fintype, Repr

structure Action (k : ℕ) (Q Γ : Type) where
  nextState : Q
  write : Fin k → Γ
  move : Fin k → Move

/-- La tabla de transición es arbitraria. Sus únicos argumentos son el
estado y el vector de símbolos leídos. Se ignora en estados terminales. -/
structure Machine (A : Type) [Fintype A] where
  tapes : ℕ
  tapes_pos : 0 < tapes
  State : Type
  Symbol : Type
  statesFinite : Fintype State
  symbolsFinite : Fintype Symbol
  blank : Symbol
  input : A ↪ Symbol
  input_ne_blank : ∀ a, input a ≠ blank
  start : State
  status : State → Status
  transition : State → (Fin tapes → Symbol) → Action tapes State Symbol

namespace Machine

variable {A : Type} [Fintype A] (M : Machine A)

/-- Las posiciones son enteras. Solo un conjunto finito de celdas contiene
símbolos distintos del blanco. -/
structure Tape where
  read : ℤ → M.Symbol
  finite : {p | read p ≠ M.blank}.Finite

def blankTape : M.Tape where
  read := fun _ => M.blank
  finite := by simp

/-- La palabra ocupa las posiciones de 0 a `w.length - 1`, sin marcadores
adicionales. Si la palabra es vacía, toda la cinta está en blanco. -/
def inputTape (w : List A) : M.Tape where
  read := fun
    | .ofNat i => (w[i]?.map M.input).getD M.blank
    | .negSucc _ => M.blank
  finite := by
    refine (Set.finite_range (fun i : Fin w.length => (i.val : ℤ))).subset ?_
    intro p hp
    cases p with
    | negSucc i => exact (hp rfl).elim
    | ofNat i =>
      by_cases hi : i < w.length
      · exact ⟨⟨i, hi⟩, rfl⟩
      · exact (hp (by simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)])).elim

/-- La escritura solo cambia la celda indicada. Escribir el blanco la borra. -/
def Tape.write {M : Machine A} (T : M.Tape) (p : ℤ) (a : M.Symbol) : M.Tape where
  read := Function.update T.read p a
  finite := by
    refine (T.finite.insert p).subset ?_
    intro i hi
    by_cases h : i = p
    · exact Or.inl h
    · right
      change Function.update T.read p a i ≠ M.blank at hi
      rwa [Function.update_of_ne h] at hi

/-- Configuración instantánea completa. Cada cinta tiene su propio cabezal. -/
structure Config where
  state : M.State
  tape : Fin M.tapes → M.Tape
  head : Fin M.tapes → ℤ

def firstTape : Fin M.tapes := ⟨0, M.tapes_pos⟩

/-- Instante cero. Solo la primera cinta recibe la palabra de entrada. -/
def initial (w : List A) : M.Config where
  state := M.start
  tape := fun i => if i = M.firstTape then M.inputTape w else M.blankTape
  head := fun _ => 0

/-- Cargar la palabra en la cinta preserva toda la información de entrada. -/
theorem initial_injective : Function.Injective M.initial := by
  have inj : Function.Injective (fun a : Option A => (a.map M.input).getD M.blank) := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (M.input_ne_blank b h.symm).elim
    · exact (M.input_ne_blank a h).elim
    · exact congrArg some (M.input.injective h)
  intro u v h
  apply List.ext_getElem?
  intro i
  apply inj
  have hi := congrArg (fun c : M.Config => (c.tape M.firstTape).read (.ofNat i)) h
  simpa [initial, inputTape] using hi

def scan (c : M.Config) : Fin M.tapes → M.Symbol :=
  fun i => (c.tape i).read (c.head i)

/-- Una transición cuesta un paso, sea cual sea el número de cintas.
Las lecturas y las posiciones de escritura proceden de la configuración
anterior. Tras la parada se conserva la configuración final. -/
def step (c : M.Config) : M.Config :=
  if M.status c.state = .running then
    let a := M.transition c.state (M.scan c)
    { state := a.nextState
      tape := fun i => (c.tape i).write (c.head i) (a.write i)
      head := fun i => c.head i + (a.move i).offset }
  else c

/-- Configuración al tiempo `t`, con la convención de parada absorbente. -/
def run (w : List A) : ℕ → M.Config
  | 0 => M.initial w
  | t + 1 => M.step (run w t)

def statusAt (w : List A) (t : ℕ) : Status :=
  M.status (M.run w t).state

/-- Tiempo exacto de ejecución, como relación. Se mide la primera llegada
a un estado terminal, incluida la posibilidad de parar en el instante cero. -/
def Time (w : List A) (t : ℕ) : Prop :=
  M.statusAt w t ≠ .running ∧ ∀ s < t, M.statusAt w s = .running

theorem time_unique {w : List A} {t u : ℕ} (ht : M.Time w t) (hu : M.Time w u) :
    t = u :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun h => hu.1 (ht.2 u h))
    (Nat.le_of_not_lt fun h => ht.1 (hu.2 t h))

/-- Después de la primera parada, el estado, las cintas y los cabezales
permanecen sin cambios. -/
theorem run_after_halt {w : List A} {t : ℕ} (ht : M.Time w t) (r : ℕ) :
    M.run w (t + r) = M.run w t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, run, ih]
    exact ite_eq_right ht.1

def Terminates (w : List A) : Prop :=
  ∃ t, M.Time w t

def Accepts (w : List A) : Prop :=
  ∃ t, M.Time w t ∧ M.statusAt w t = .accept

def Rejects (w : List A) : Prop :=
  ∃ t, M.Time w t ∧ M.statusAt w t = .reject

/-- La parada es obligatoria. En ambos casos la decisión debe ser correcta
y el número de transiciones debe ser a lo sumo `budget`. -/
def DecidesWithin (w : List A) (P : Prop) (budget : ℕ) : Prop :=
  (∃ t ≤ budget, M.Time w t) ∧ (M.Accepts w ↔ P) ∧ (M.Rejects w ↔ ¬P)

end Machine

/-! ## Tiempo determinista con una medida de tamaño explícita -/

/-- Para una codificación y una medida fijadas, una sola máquina debe
decidir correctamente todas las instancias, dentro de la cota indicada.
La máquina no recibe como datos ni la medida ni el presupuesto de tiempo. -/
def DTIME {X A : Type} [Fintype A] (E : Computability.Encoding X A)
    (size : X → ℕ) (bound : ℕ → ℕ) : Set (Set X) :=
  { L | ∃ M : Machine A, ∀ x : X,
      M.DecidesWithin (E.encode x) (x ∈ L) (bound (size x)) }

end Mumup

/-- El dominio de instancias es el de todas las fórmulas CNF, incluidas
las vacías y las que tienen cláusulas vacías. Las palabras ajenas a la
imagen de la codificación no representan instancias de este dominio. -/
def MUMUP : Prop :=
  Mumup.SAT ∈ Mumup.DTIME Mumup.cnfEncoding Mumup.literalCount (fun n => 2*n + 10)

/-! ## Busqueda automatica de demostraciones -/



open Lean Meta Elab Tactic

namespace MumupSearch

public meta def candidates : TacticM (Array Name) := do
  let env ← getEnv
  let mut result : Array Name := #[]

  for (name, info) in env.constants.toList do
    match info with
    | .thmInfo _ =>
      result := result.push name
    | .ctorInfo _ =>
      result := result.push name
    | _ => pure ()

  return result

public meta partial def search
    (depth : Nat)
    (lemmas : Array Name)
    (visited : List String) : TacticM Unit := do

  pruneSolvedGoals

  let goals ← getGoals

  if goals.isEmpty then
    return

  if depth == 0 then
    throwError "Depth limit reached"

  let goal ← getMainGoal

  let key ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    return (← ppExpr target).pretty

  if visited.contains key then
    throwError "Repeated goal"

  let visited := key :: visited

  let tactics ← sequence [
    `(tactic| assumption),
    `(tactic| rfl),
    `(tactic| exact?),
    `(tactic| intro),
    `(tactic| constructor)
  ]

  -- Stage 1: standard tactics.

  for tac in tactics do
    let saved ← Tactic.saveState

    try
      evalTactic tac

      search
        (depth - 1)
        lemmas
        visited

      return

    catch _ =>
      saved.restore

  -- Stage 2: automatic theorem application.

  for name in lemmas do
    let saved ← Tactic.saveState

    try
      let g ← getMainGoal
      let remaining := (← getGoals).drop 1

      let subgoals ← g.withContext do
        let expr ← mkConstWithFreshMVarLevels name
        g.apply expr

      setGoals (subgoals ++ remaining)

      search
        (depth - 1)
        lemmas
        visited

      return

    catch _ =>
      saved.restore

  throwError "No proof found at this depth"

elab "mumup_search" depth:num : tactic => do

  let lemmas ← candidates

  logInfo m!"Loaded {lemmas.size} candidates"

  search depth.getNat lemmas []

end MumupSearch

-- Independent test.

example (P Q : Prop)
    (h : P)
    (k : P → Q) : Q := by
  mumup_search 3

-- MUMUP proof search.

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem MUMUP_theorem : MUMUP := by

  unfold MUMUP Mumup.DTIME

  change ∃ M : Mumup.Machine Mumup.Token,
    ∀ x : Mumup.CNF,
      M.DecidesWithin
        (Mumup.cnfEncoding.encode x)
        (x ∈ Mumup.SAT)
        (2 * Mumup.literalCount x + 10)

  mumup_search 5

#print axioms MUMUP_theorem
