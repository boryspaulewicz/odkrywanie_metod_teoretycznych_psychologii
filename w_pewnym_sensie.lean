----------------------------------------------------------------------------------------------------
-- W PEWNYM SENSIE (albo wieloznaczność i polimorfizm ad hoc)

/-
Pogadamy sobie tym razem o sprawach, bez których trudno by nam było sensownie zapanować nawet tylko
nad tą odrobiną teorii prawdopodobieństwa, której będziemy potrzebować do sformalizowania pewnego
prostego przykładu wnioskowania statystycznego. Za to mniej więcej w trakcie którejś aktywnej
powtórki (zakładam, że Ci się zdarzają) tego mniej więcej skryptu być może zaczniesz na dobre czuć,
że nabierasz metateoretycznego, teoretycznego, matematycznego, metamatematycznego i
programistycznego rozpędu.

Zaczniemy od robienia porządków. Porządek to *relacja binarna*, czyli *predykat dwuargumentowy*. Na
przykład, dotyczący (znowu) liczba naturalnych:
-/

axiom N : Nat → Nat → Prop -- `N` to tutaj skrót od "Nie mniej jakieś niż"

-- O jakiego rodzaju bycie-nie-mniej-jakieś-niż by tu nie chodziło, jeżeli ta relacja ma zasługiwać
-- na taką nazwę, każda liczba naturalna powinna być taka względem *samej siebie*. Tą własność
-- relacji nazywamy *zwrotnością*:

axiom N.refl : ∀ n : Nat, N n n -- `refl` to skrót od "reflexivity"

-- No i oczywiście, żeby ta relacja była w jakimś sensie sposobem uporządkowywania liczb
-- naturalnych, powinna być też *przechodnia*:

axiom N.trans : ∀ a b c : Nat, N a b → N b c → N a c

-- Każda relacja, która jest zwrotna i przechodnia, to tak zwany *praporządek*, a po angielsku
-- *preorder*. Na przykład, relacja `≤` (`\le`), określona na liczbach naturalnych, spełnia te
-- wymagania, a więc jest praporządkiem. Akurat ta relacja spełnia też inne wymagania, na przykład,
-- ...

#check @Nat.le_or_ge -- `Nat.le_or_ge : ∀ (m n : Nat), m ≤ n ∨ n ≤ m`

-- ... ale tego, to znaczy porównywalności każdej pary termów (elementów) typu (zbioru), *nie*
-- wymagamy od *praporządku*. *Nie* wymagamy też od praporządku *antysymetrii*:

#check @Nat.le_antisymm -- `Nat.le_antisymm : ∀ {n m : Nat}, n ≤ m → m ≤ n → n = m`

-- Od dłuższego czasu zajmuje nas pewien praporządek dotyczący zdań. Chodzi oczywiście o relację
-- dowiedlności:

def D : Prop → Prop → Prop := fun p : Prop => fun q : Prop => p → q
-- Czy widzisz, że `D` (czyli tutaj de facto, a dokładniej z definicji, `→`) to jednocześnie
-- *działanie binarne na zdanich* i *dwuargumentowy predykat* (określony) *na zdaniach*, czyli
-- *relacja binarna na zdaniach*?:

#check D -- `D : Prop → Prop → Prop`

-- Bo `D` z każdej uporządkowanej pary zdań robi zdanie. Tak samo jak istniejące aksjomatycznie `N`
-- to dwuargumentowy predykat na liczbach naturalnych, czyli relacja binarna na liczbach
-- naturalnych, bo `N` z każdej uporządkowanej pary liczb naturalnych robi zdanie:

#check N -- `N : Nat → Nat → Prop`

-- Dla porównania, `+` to *działanie* binarne na liczbach, ale *nie* relacja binarna na liczbach (a
-- więc też nie predykat), bo `m + n`, gdzie `m n : Nat`, *nie jest zdaniem*.

-- Tak możemy udowodnić zwrotność `D`, ...
example (p : Prop) : D p p := by
  unfold D
  exact id

-- ..., a tak przechodniość:
example (p q r : Prop) : D p q → D q r → D p r := by
  unfold D
  intro h1 h2 hp
  apply h2
  apply h1
  exact hp

/-
Jeżeli masz ochotę, zachęcam do skopiowania definicji `D` do innego pliku o rozszerzeniu ".lean" i
spróbowania samodzielnego udowodnienia tych własności.

Każdy dowód implikacji `p → q` jest dowodem zachodzenia relacji dowiedlności `D` i vice versa. W
zasadzie nie mówimy tu nic innego jak to, że zamiast *pisać* `→` *między dwoma zdaniami*, możemy
równie dobrze *pisać* `D` *przed dwoma zdaniami*, i to będzie, *niezależnie od wybranej pisowni*,
relacja (co najmniej) zwrotna i przechodnia. A więc relacja dowiedlności to praporządek. Można
powiedzieć, że w pewnym sensie (there is a sense in which) istnieje relacja praporządu na zdaniach.
To zdecydowanie *nie jedyny* taki *sens*. Na przykład, relacja ...
-/

def D' (p q : Prop) : Prop := q → p
-- tak tak, strzałka implikacji jest tu skierowana w drugą stronę!

-- ... to też praporządek (tym razem w notacji "bardziej matematycznej"):

example : ∀ p : Prop, D' p p                       := fun p : Prop => fun hp : p => hp
example : ∀ p q r : Prop, D' p q → D' q r → D' p r := sorry -- zadanie?

-- I to też jest (cokolwiek "patologiczny", ale jednak) praporządek, bo, jak by na to nie patrzeć,
-- spełnia wszystkie oficjalne wymagania:

def D'' (p _ : Prop) : Prop := p → p
example : ∀ p : Prop, D'' p p := fun _ => id
example : ∀ p q r : Prop, D'' p q → D'' q r → D'' q r := by
  intro p q r
  simp -- to taka taktyka "wytrych" (dlatego nie polecam jej używać początkującym)

/-
Jak widać, zdania można uporządkować na różne sposoby, nawet gdy ograniczymy się tylko do porządków
opartych w jakiś sposób na dowodach implikacji. A dlaczego tak jest, że na różne? Po prostu dlatego,
że relacje, a ogólnie predykaty, *definiujemy jak chcemy*. Bo wszelkie relacje, predykaty i
aksjomaty to pewne *wybory językowe i pojęciowe*.

*Dowód* zachodzenia relacji musi spełniać pewne wymagania, zależne od jej definicji, a więc nie jest
arbitralny, ale *charakter* relacji (albo predykatu) jest ograniczony tylko przez naszą wyobraźnię
(i wymagania składniowe języka teorii typów). I wbrew pozorom nierzadko jest tak, że jesteśmy niemal
zmuszeni, żeby pewne relacje zapisywać odwrotnie, tak jak w przykładzie `D'`.

Oczywiście, zależnie od kontekstu pewne relacje czy predykaty mogą się wydawać narzucające się,
intuicyjne, podstawowe, naturalne, czy kanoniczne, a inne zdecydowanie nie, ale to wynika *tylko* z
powszechności pewnych problemów, naszych przyzwyczajeń i preferencji, albo zastosowań tego lub
owego. Tak jak orzeczenia możemy wymyślać do woli, tak też predykaty i relacje (i aksjomaty) możemy
wymyślać do woli.

Jak już je wymyślimy, to możemy zacząć rozwijać teorię dotyczącą danej relacji, predykatu, albo
zbioru aksjomatów. I wtedy najwygodniej jest rozwijać tą teorię w tekście mniej więcej w tym stylu:

"Niech `R` będzie praporządkiem określonym na zbiorze `Z`, to znaczy, niech `R` będzie relacją
zwrotną (`∀ x ∈ Z, R x x`) i przechodnią (`∀ x y z ∈ Z, R x y → R y z → R x z`). Wtedy ... <i tu
wprowadzamy ewentualne kolejne definicje i udowadniamy twierdzenia dotyczące praporządków>"

W tym sposobie pisania, myślenia i używania matematyki chodzi o to, żeby można było używać twierdzeń
i definicji dotyczących praporządków w najrozmaitszych kontekstach do najrozmaitszych struktur.
Dlatego zaczynamy od *jakiejś* relacji spełniającej określone wymagania, określonej na *jakimś*
zbiorze. To użytkownik teorii ma sobie ostatecznie znaleźć przykłady zastosowań teorii, dokładnie
tak, jak użytkownik biblioteki programistycznej trafia czasem na problemy, które może rozwiązać
takimi albo innymi narzędziami dostępnymi w tej bibliotece.

Niestety, ani naszych aksjomatów dotyczących `N`, ani defincji `D`, `D'` i `D''` nie możemy używać w
ten sposób. Lean nie ma wbudowanego mechanizmu traktowania *aksjomatów* jak parametrów, ani
uzmienniania tego, co jest z definicji stałe. Dlatego teorie aksjomatyczne formalizujemy w Leanie
zwykle w inny sposób, to jest korzystając z *klas typów* i *polimorfizmu ad hoc*.
-/

----------------------------------------------------------------------------------------------------
-- KLASY TYPÓW, INSTANCJE, DZIEDZICZENIE, SYNTEZA INSTANCJI I POLIMORFIZM AD-HOC

class Preorder (Z : Type) where
  R : Z → Z → Prop
  refl  : ∀ x : Z, R x x
  trans : ∀ x y z : Z, R x y → R y z → R x z

/- Porównaj ten formalny zapis z następującym tekstem w języku naturalnym:

"Praporządek na zbiorze `Z` to taka relacja binarna `R` określona na tym zbiorze, która jest zwrotna
(`∀ x ∈ Z, R x x`) i przechodnia (`∀ x, y, z ∈ Z, R x y → R y z → R x z`)."

Blisko, prawda? Czy widzisz, że trudno byłoby tego rodzaju wypowiedzi w języku naturalnym
formalizować w pełni w bardziej zwięzły i "naturalny" sposób?

To definicja *klasy*. Każdą taką definicję można rozumieć jako *ogólne*, zwykle *wieloaspektowe*
*pojęcie*. *Pola składowe* (albo po prostu pola albo składowe) klasy to własności, które musi w
jakiś sposób spełniać albo "wypełniać" każda jej *instancja*, czyli przypadek szczególny albo
przykład. Zwracam uwagę, że własności danej klasy mogą być określone w kategoriach jej innych
własności, na przykład, zwrotność i przechodniość dotyczy tutaj (ewentualnej) "zawartości" pola `R`.

Sam fakt, że coś można *zapisać jako* instancję danej klasy, stanowi już *dowód*, że to coś spełnia
wymagania zawarte w definicji tej klasy:
-/

instance : Preorder Nat where
  R := Nat.le -- to jest "oficjalna" nazwa relacji `≤` na liczbach naturalnych
  refl := Nat.le_refl -- to nazwa dowodu zwrotności tej relacji
  trans := by intro x y z; exact Nat.le_trans
  -- tak dziwnie, bo akurat `Nat.le_trans` używa parametrów implicitnych

/-
Lean nie zgłasza tu błędów, a więc relacja `Nat.le`, czyli `≤`, ma wszystkie własności praporządku.
Niby to nie jest twierdzenie, ale de facto jest, ponieważ *poprawność składniowa* tej instancji jest
*faktem potwierdzającym pewne zdanie*. Inaczej mówiąc, poprawność składniowa tak zapisanej instancji
klasy `Preorder` to dowód jak każdy inny, w tym wypadku to dowód zdania o treści "`Nat.le` jest
praporządkiem".

Może jeszcze dwa przykłady:
-/

instance : Preorder Prop where
  R := fun p : Prop => fun q : Prop => p → q
  refl := by intro x; exact id
  trans := by intro x y z hxy hyz hx; exact hyz (hxy hx)

instance : Preorder Prop where
  R := fun p : Prop => fun q : Prop => q → p
  refl p := fun hp => hp -- tak też można
  -- trochę to skomplikowałem dla celów dydaktycznych:
  trans := by intro x y z hyx hzy hz; apply hyx; apply hzy; assumption

/-
Widzimy wyżej, po raz kolejny, że z relacji dowiedlności można zrobić praporządek na co najmniej dwa
sposoby. Być może jest już dla Ciebie w tym momencie jasne, że różnych sposobów "zrobienia" czy
raczej *zobaczenia w tym lub owym* tego rodzaju relacji jest nieskończenie wiele. Mamy tu zatem do
czynienia z *kontrolowaną wieloznacznością*, na którą składają się:

- abstrakcyjnie rozumiana *struktura* albo *sposób opisu* czy *widzenia* czy *myślenia* o czymś

- *sposoby dopasowania* do tego lub owego czy zobaczenia w tym lub owym tej struktury

To w zasadzie nic innego jak *dopasowywanie wzorca* do różnych przypadków szczególnych tego wzorca.
Klasa typów to pewien *szablon*, który możemy próbować przykładać do przeróżnych rzeczy i sprawdzać,
czy do tych rzeczy w taki czy inny sposób pasuje. Czyli to jest coś takiego jak *stosowanie pojęć*
do *wstępnego określenia* jakiejś "sytuacji".

Przy okazji warto zauważyć, że to jest również w pewnym sensie *wieloznaczność dualna* względem tej,
z którą spotkaliśmy się w skrypcie pO dRUGIEJ sTRONIE. Wtedy chodziło głównie o to, że ...

- można zobaczyć różne rzeczy *w* tej samej strukturze formalnej

... a teraz chodzi o to, że ...

- można zobaczyć różne rzeczy *przez* tą samą strukturę formalną (jak przez okulary)

... albo za jej pomocą, albo (niemal dosłownie) *w ramach* tej samej struktury (albo perspektywy).
Tutaj na przykład przekonaliśmy się, w jaki sposób różne "zestawy elementów" dają się "zobaczyć"
jako pasujące do "ram" określonych przez (powiązane ze sobą) własności wyrażone za pomocą definicji
klasy `Preorder`.

Zgodnie z interpretacją, że klasy typów są jak definicje *abstrakcyjnych pojęć*, możemy robić
również takie rzeczy:
-/

class Poset (typ : Type) extends Preorder typ where
  antisymm : ∀ x y : typ, R x y → R y x → x = y

/-
*Częściowy porządek* ─ nazywany też zwykle po prostu *porządkiem*, bo to jest najczęściej
występujący porządek w matematyce ─ to każda relacja praporządku, która jest dodatkowo
antysymetryczna. Fragment `extends Preorder` mówi, że klasa `Poset` (to skrót od "partially ordered
set") ma wszystkie pola klasy `Preorder`, czyli *dziedziczy* po tej klasie, czyli wszystkie posety
są *przypadkami szczególnymi* preorderów. Preorder *jako pojęcie* różni się od posetu *jako pojęcia*
tylko dodatkowym wymaganiem antysymetryczności. Widzisz, jak bardzo *formalizm* pasuje tu do
objaśnienia w języku *naturalnym*?

Na razie widzimy pewną *oszczędność w pisaniu definicji* (tutaj `Poset`-u) i jawne kodowanie relacji
bycia "specjalizacją" (albo równoważnie bycia uogólnieniem) między pojęciami (`extends` można
rozumieć jako bycie szczególnym przypadkiem albo podkategorią albo właśnie specjalizacją). To już
sporo, ale ważniejsze jest to:

Po pierwsze, jeżeli udowodnimy jakieś twierdzenie dotyczące preorderów, to dzięki mechanizmowi
dziedziczenia to twierdzenie będzie automatycznie działało dla każdego posetu. Wystarczy je
udowodnić *raz*, na najwyższym możliwym poziomie ogólności. Właśnie tego rodzaju "potencjał ekonomii
środków" jest jednym z głównych powodów, dla których definicje matematyczne bywają niezbyt
intuicyjne.

Chodzi w tym po prostu o znajdywanie takich perspektyw (czyli sposobów definiowania /
aksjomatyzowania), które sprawdzają się najlepiej na etapie rozwijania i stosowania teorii (czyli na
etapie dowodzenia rozmaitych twierdzeń i rozwiązywania problemów matematycznych). W programowaniu
jest podobnie: jeśli zechcemy napisać bibliotekę programistyczną, która będzie umożliwiała na
przykład rysowanie na ekranie punktów i odcinków, to będzie (znacznie) lepiej, jeśli będziemy mogli
napisać *jedną* procedurę na przykład do przesuwania albo obracania, która będzie działała zarówno
dla punktów jak i odcinków, a może nawet *wszelkich* przyszłych rodzajów struktur geometrycznych,
które zechcemy może kiedyś również traktować w tej bibliotece jak podstawowe czy dane. W końcu my
ludzie, *rozumiemy* co to znaczy przesuwać *jakiś* obiekt w przestrzeni. Podobnie jest w naszych
kuchniach: w szufladach mamy głównie takie noże, którymi możemy kroić lub smarować różne rzeczy, a
noży wyspecjalizowanych, takich jak nóż do otwierania ostryg, mamy tam mało, jeśli w ogóle mamy
jakieś. Podobnie jest w życiu: nierzadko jest tak, że najchętniej uczymy się lub szukamy takich
*sposobów działania*, które są względnie *uniwersalne*. No i tak samo jest w każdej *nauce*,
ponieważ w naukach szukamy *ogólnych praw* i wyjaśnień *możliwie uniwersalnych*.

Za każdym razem chodzi (między innymi) o *ekonomię środków*, którą zapewnia nam taki czy inny rodzaj
*hierarchii abstrakcji* albo, równoważnie, hierarchii specjalizacji, gdzie te hierarchie
abstrakcyjnych pojęć stosujemy w sposób, który można rozumieć jako pewien rodzaj *wieloznaczności*.

(nawiasem mówiąc, takie hierarchie mają najczęściej strukturę posetu!)

Po drugie, możemy teraz udowadniać twierdzenia dotyczące posetów *zanim* skonstruujemy jakiekolwiek
instancje tej klasy. Na przykład, twierdzenie `init_is_unique` mówi, że każde dwa termy, które,
każdy z osobna, są "w relacji posetowej" do każdego innego termu, są równe (przypomniał Ci się może
obiekt początkowy?). Dowód wymaga tylko skorzystania z antysymetryczności, bo skoro `x` jest w
relacji posetowej względem każdego termu, i `y` tak samo, to `x` i `y` są w takiej relacji wobec
siebie nawzajem, na oba możliwe sposoby, a wobec tego `x` i `y` spełniają oba poprzedniki implikacji
wyrażającej wlasność antysymetryczności (czasami warto spróbować sobie samemu objaśnić dowód w
języku naturalnym):
-/

-- zaraz wyjaśnię, o co chodzi z tymi nawiasami kwadratowymi
theorem init_is_unique (typ : Type) [p : Poset typ] : -- to są parametry tego twierdzenia
  ∀ x y : typ, ((∀ z : typ, p.R x z) → (∀ z : typ, p.R y z) → x = y) := by -- a to udowodnione zdanie
    intro x y h1 h2
    exact Poset.antisymm x y (h1 y) (h2 x)

-- A po trzecie: Znasz już notację dla parametrów implicitnych, prawda? Na przykład, ...

-- `def nazwa_stałej ... {term : Typ} ...`

-- ... można czytać jako: Lean, domyśl się się wartości tego parametru automatycznie z kontekstu
-- zastosowania tej stałej. Z kolei zapis ...

-- `[p : Poset typ]`

-- ... czytamy jako: Lean, znajdź mi *ostatnio zdefiniowaną* instancję `p` klasy `Poset` dla typu
-- `typ`, *gdy zajdzie taka potrzeba*, a tymczasem ja będę tu teraz odkrywał(a) rozmaite prawdy na
-- temat *jakiegoś* posetu określonego na bliżej nieokreślonym typie `typ`.

-- To może znowu kilka przykładów?

instance : Poset Nat where
  R := Nat.le
  refl := Nat.le_refl
  trans (m n k: Nat) := Nat.le_trans -- tak też można definiować takie pole
  antisymm (m n : Nat) := Nat.le_antisymm

instance : Poset Nat where
  R := Nat.le
  refl := Nat.le_refl
  trans (m n k: Nat) := Nat.le_trans
  antisymm (m n : Nat) := Nat.le_antisymm

#check init_is_unique String
-- To błąd, bo Lean nie zna żadnego przykładu posetu określonego na typie `String`.

#check init_is_unique Nat
  -- `∀ x y : Nat, ((∀ z : Nat, Preorder.R x z) → (∀ z : typ, Preorder.R y z) → x = y)` i tym razem
  -- Lean nie grymasi, bo skonstruowaliśmy / zdefiniowaliśmy poset na typie `Nat`. W dodatku na
  -- *dwa* sposoby, co znaczy, że tutaj Lean *nie* korzysta z tego pierwszego.

-- Zadanie 1: Inspirując się strukturą klas `Preorder` i `Poset`, zdefiniuj klasy `Magma`,
-- `Semigroup` i `Monoid`. Klasa `Magma` ma mieć tylko jedno pole o nazwie `op` (jak "operacja"),
-- które ma być *działaniem binarnym* na termach typu będącego jedynym parametrem tej klasy. Albo
-- wiesz co, może lepiej na tym etapie pomogę Ci trochę w zrobieniu tego zadania:

class Magma (typ : Type) where
  op : typ → typ → typ -- już wiesz, że równie dobrze można było napisać np. `op (a b : typ) : typ`?

-- Magma to przykład bardzo prostej *struktury algebraicznej*. Byłbym zapomniał ─ zaczynasz
-- się właśnie oswajać z *algebrą abstrakcyjną*. Jedyne, czego wymagamy od czegoś, co nazywamy
-- magmą, to istnienie jakiegoś działania binarnego. Na przykład, dodawanie jest działaniem binarnym
-- na liczbach naturalnych, ...

instance : Magma Nat where
  op := Nat.add

-- ... podobnie jak odejmowanie (można też pisać w jednej linii), ...

instance : Magma Nat where op := Nat.sub -- tak "oficjalnie" nazywa się odejmowanie liczb naturalnych

-- ... i taka dosyć dziwna operacja binarna (sic! <jedyne wymaganie, które musi spełniać działanie
-- binarne jako takie, to zwracanie *jakiegoś* termu danego typu dla każdej pary uporządkowanej
-- termów tego typu>), ...

def ss (_ _ : Nat) : Nat := 67
instance : Magma Nat where op := ss

-- ... i takie działania na zdaniach, ...

-- Lean domyśla się, że parametry `op` muszą mieć tutaj typ `Prop`:
instance : Magma Prop where op p q := p → q
instance : Magma Prop where op p q := p ∧ q
instance : Magma Prop where op p q := p ∨ q
instance : Magma Prop where op p q := ¬p ↔ q -- bo czemu nie
instance : Magma Prop where op p _ := p

-- ... i mnożenie liczb naturalnych (o "oficjalnej" nazwie `Nat.mul`):

instance : Magma Nat where op := Nat.mul

-- To nam się niedługo przyda: Lean pozwala pisać rzeczy w stylu `m + n`, jeżeli z góry wie, jak ma
-- przetłumaczyć tą *infiksową notację* na zwykłą aplikację jakiejś zdefiniowanej wcześniej funkcji
-- dwuargumentowej. Informujemy go o tym tworząc instancje klasy `Add α` (gdzie `α` to parametryczny
-- typ), która ma tylko jedno pole o nazwie `add : α → α → α`. Na przykład:

instance : Add Prop where
  add p q := p ∨ q

-- Teraz możemy nadal korzystać ze standardowego oznaczenia alternatywy, ale możemy też pisać tak
-- (`+` zamiast `∨`):
example (p q : Prop) : p → p + q := fun hp => Or.inl hp

-- Czujesz *mniej więcej*, o co w tym chodzi? No to lecimy dalej. *Półgrupa* to magma spełniająca
-- dodatkowo warunek *łączności* (ang. associativity):

-- To się zaraz przyda (tak tak, instancje mogą zależeć od innych instancji, w tym również takich,
-- które *jeszcze nie istnieją*):
instance (α : Type) [m : Magma α] : Add α where add := m.op -- tym razem bez wcięcia

class Semigroup (typ : Type) extends Magma typ where
  -- zastosowanie tu notacji prefiksowej (`op x y` zamiast `x op y` <jak w `x + y`>) mogłoby być
  -- dezorientujące, ...
  --
  -- `op_assoc : ∀ x y z : typ, op (op x y) z = op x (op y z)`
  --
  -- ... dlatego skorzystamy z ostatniej instancji i faktu, że klasa `Semigroup` dziedziczy po
  -- klasie `Magma`, wobec czego wszelkie działania magmowe i półgrupowe możemy teraz zapisywać w
  -- notacji infiksowej za pomocą symbolu `+`:
  op_assoc : ∀ x y z : typ, (x + y) + z = x + (y + z) -- to nie(koniecznie) jest dodawanie liczb!
  -- Znacznie lepiej, prawda?

instance : Semigroup Nat where
  -- `Nat.mul_assoc` to dostępny w Leanie dowód łączności mnożenia liczb naturalnych
  op_assoc := Nat.mul_assoc

-- A co z polem `op` w tej ostatniej instancji? Lean domyślił się jego wartości, ponieważ *ostatnio*
-- zdefiniowana instancja magmy *dla typu `Nat`* miała w tym polu mnożenie, a dowód łączności
-- zastosowany w instancji powyżej (`Nat.mul_assoc`) dotyczy właśnie mnożenia.

instance : Semigroup Nat where
  -- Wartość `op` trzeba tu podać jawnie, bo ostatnią instancją magmy w tym miejscu kodu jest
  -- mnożenie, a nie dodawanie (patrz błąd poniżej):
  op := Nat.add
  op_assoc := Nat.add_assoc

instance : Semigroup Nat where op_assoc := Nat.add_assoc -- błąd

-- Instancje klasy `Mul` "obsługują" notację infiksową za pomocą symbolu `*`:
instance (α : Type) [m : Magma α] : Mul α where mul := m.op

-- *Monoid*, który będzie dla nas od pewnego momentu ważny, to z kolei półgrupa z wyróżnionym
-- elementem neutralnym:
class Monoid (M : Type) extends Semigroup M where
  unit : M
  -- ponieważ stworzyliśmy instancje klas notacji infiksowych `+` (`Add`) i `*` (`Mul`) dla
  -- (parametrycznej) magmy, to możemy stosować obie te notacje zamiennie dla wszelkich magm, a więc
  -- też półgrup i monoidów.
  unit_op : ∀ m : M, unit + m = m
  op_unit : ∀ m : M, m * unit = m -- `+` i `*` to tutaj *ta sama* operacja
-- obie własności (`unit_op` i `op_unit`) są potrzebne, bo działanie monoidalne *nie* musi być
-- *przemienne*

-- (Nawiasem mówiąc, czy to nie zabawne, że od pewnego czasu piszę do Ciebie zdaniami w rodzaju
-- "stworzyliśmy instancje klas notacji infiksowych `+` (`Add`) i `*` (`Mul`) dla (parametrycznej)
-- magmy". Ciekawe, co by na to powiedziała Twoja babcia.)

-- Składowa `unit` zachowuje się jak `0` w dodawaniu albo `1` w mnożeniu (albo `False` w
-- alternatywie albo `True` w koniunkcji), czyli to jest *element neutralny* (ze względu na dane
-- działanie monoidalne).

-- Dodawanie liczb naturalnych jest łączne i ma element neutralny, wobec czego *w tym sensie* (albo
-- w ten sposób) liczby naturalne są monoidem, ...

instance : Monoid Nat where
  op := Nat.add
  op_assoc := Nat.add_assoc
  unit := 0
  unit_op := Nat.zero_add
  op_unit := Nat.add_zero

-- ... a ponieważ mnożenie jest również łączne i ma element neutralny, to liczby naturalne są
-- monoidem również w ten sposób:

instance : Monoid Nat where
  op := Nat.mul
  op_assoc := Nat.mul_assoc
  unit := 1
  unit_op := Nat.one_mul
  op_unit := Nat.mul_one

-- Wreszcie *grupa* to taki monoid, że każdy element ma swoją odwrotność (ze względu na dane
-- działanie <`inv` to skrót od "inverse">):
class Group (α : Type) extends Monoid α where
  inv (g : α) : α
  inv_op : ∀ g : α, (inv g) * g = unit
  op_inv : ∀ g : α, g * (inv g) = unit

-- Liczby naturalne *nie* są grupą ze względu na dodawanie czy mnożenie, bo ani liczby ujemne (czyli
-- odwrotności liczb ze względu na dodawanie), ani ułamki (którymi są odwrotności liczb naturalnych
-- ze względu na mnożenie) nie są liczbami naturalnymi.

-- Wydaje mi się, że pora na przerwę (i może kilka rozłożonych w czasie powtórek), prawda?

-- PS. Zadanie 2: Czy potrafisz wyrazić formalnie, a może nawet udowodnić twierdzenie, że każdy
-- element grupy ma dokładnie jedną, czyli unikalną odwrotność, która w dodatku działa z obydwu
-- stron (niezależnie od tego, czy mamy do czynienia z grupą *przemienną*, czy nie)? Unikalność
-- termu spełniającego jakąś własność wyrażamy zwykle w stylu, który pojawił się przy okazji
-- twierdzenia `init_is_unique`: Jeżeli dwa (niekoniecznie różne!) termy, `t1` i `t2`, spełniają
-- predykat `P`, to `t1 = t2`. Czyli istnieje tylko jeden term spełniający `P`. Uprzedzam jednak, że
-- dla kogoś początkującego samo sformalizowanie tego zdania to już spore wyzwanie. Być może warto
-- spróbować najpierw zrobić *część* tego zadania, *pisząc swobodnie i skrótowo na kartce*:
--
-- Niech `g` będzie jakimś elementem jakiejś grupy, a `h` i `i` jego (niekoniecznie różnymi)
-- odwrotnościami. Wtedy `h * g = ...` i `g * h = ...`, a poza tym `i * g = ...` i `g * i = ...`, a
-- więc ...
