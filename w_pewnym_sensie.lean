----------------------------------------------------------------------------------------------------
-- W PEWNYM SENSIE (albo wieloznaczność i polimorfizm ad hoc)

/-
Pogadamy sobie tym razem o sprawach, bez których trudno by nam było sensownie zapanować nawet tylko
nad tą odrobiną teorii prawdopodobieństwa, której będziemy potrzebować do sformalizowania pewnego
prostego przykładu wnioskowania statystycznego. Za to mniej więcej w trakcie którejś *aktywnej
powtórki* (zakładam, że Ci się zdarzają) właśnie tego skryptu być może zaczniesz na dobre czuć, że
nabierasz metateoretycznego, teoretycznego, matematycznego, metamatematycznego i programistycznego
rozpędu.

Zaczniemy od robienia porządków.

Porządek to *relacja binarna*, czyli *predykat dwuargumentowy*, na przykład, dotyczący (znowu)
liczba naturalnych:
-/

axiom N : Nat → Nat → Prop -- `N` to tutaj skrót od "Nie mniej jakieś niż"

-- O jakiego rodzaju bycie nie-mniej-jakieś-niż by tu nie chodziło, jeżeli ta relacja ma pasować do
-- takiej charakterystyki, każda liczba naturalna powinna być taka względem *samej siebie*. Tą
-- własność relacji nazywamy *zwrotnością*:

axiom N.refl : ∀ n : Nat, N n n -- `refl` to skrót od "reflexivity"

/-
Własność zwrotności jest o tyle szczególna, że ma w pewnym sensie charakter kosmetyczny. Mam na
myśli coś takiego: Gdy rozważamy relacje `≤` i `<` między liczbami, to one różnią się *tylko*
zwrotnością. Mówiąc dokładniej, w przypadku `≤` *każda* liczba jest w tej relacji do samej siebie, a
w przypadku `<` *żadna*, czyli relacja `<` jest *przeciwzwrotna*. Jeżeli mamy jakąś relację i ona
jest zwrotna albo przecizwrotna, to zawsze możemy uzyskać jej odpowiednio przeciwzwrotny albo
zwrotny odpowiednik po prostu dodając odpowiednią regułę ("`<` *lub równe*" albo "`≤` *i różne*") i
"obraz sytuacji", który ta relacja oddaje, pozostanie w zasadzie ten sam.

Ten "obraz sytuacji" będzie "w zasadzie ten sam" w znaczeniu *technicznym*: Jeżeli do `<` dodamy
regułę "lub równe", to uzyskamy `≤`, a jeżeli dodamy do `≤` regułę "i różne", to uzyskamy
`<`:
-/

def mniejsza (m n : Nat) : Prop := m < n
def mniejsza_lub_równa (m n : Nat) : Prop := m ≤ n

-- Ta funkcja przerabia relację dodając warunek "lub `m = n`":
def uzwratnianie (relacja : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun (m : Nat) => fun (n : Nat) => (relacja m n) ∨ (m = n)
-- A ta funkcja dodaje warunek "i `m ≠ n`":
def odzwratnianie (relacja : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun (m : Nat) => fun (n : Nat) => (relacja m n) ∧ (m ≠ n)

-- To tylko przykład ilustrujący, jak można by się zabrać do udowodnienia, że te dwa przekształcenia
-- powyżej składają się (w obie strony) na identyczność, czyli są względem siebie odwrotne:
example (m n : Nat) : (uzwratnianie mniejsza) m n → (m ≤ n) := by
  intro h
  rw [uzwratnianie,mniejsza] at h
  apply Or.elim h
  have ⟨h1, h2⟩ := (Nat.le_iff_lt_or_eq (n := m) (m := n))
  intro h3
  apply h2
  apply Or.inl h3
  intro h1
  have ⟨h2,h3⟩ := Nat.le_iff_lt_or_eq (n := m) (m := n)
  apply h3
  apply Or.inr
  assumption

/-
Oznaczmy funkcję, która pobiera relację (będącą u nas pewną funkcją!)

No i oczywiście, żeby ta relacja była w jakimś sensie sposobem uporządkowywania liczb naturalnych,
powinna być też *przechodnia*:
-/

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
podjęcia próby samodzielnego udowodnienia tych własności.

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

Może to Ci ułatwi zapamiętywanie szczegółów: Preorder to relacja taka jak `<`, a poset to relacja
taka jak `≤`, ale w obydwu przypadkach *nie* wymagamy, żeby wszystkie pary uporządkowane termów
danego typu były *porównywalne*. Na przykład, ...

-- `{R a b, R c d, R d e, R c d, R a a, R b b, R c c, R d d}`

... to poset, a więc to również preorder (zapisany tutaj jako *zbiór zdań prawdziwych*). W tym
posecie `a` jest porównywalne tylko ze sobą i z `b`. Gdyby ten poset przedstawić za pomocą takich
*drzew*, że jeżeli `R x y`, to `x`  i `y` są połączone dokładnie jedną kreską i `y` jest narysowane
nad `x`, to `a` i `b` byłyby końcami *osobnego* drzewa (złożonego z jednej gałęzi).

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
*sposobów działania*, które są względnie *uniwersalne*.

No i tak samo jest w każdej *nauce*, ponieważ w naukach szukamy *ogólnych praw* i wyjaśnień
*możliwie uniwersalnych*. Na przykład, w psychologii mamy rozmaite hierarchie pojęć dotyczących
funkcji poznawczych: pamięć proceduralna i deklaratywna to specjalne przypadki pamięci trwałej, a
czujność, selekcja i wykonywanie zadań jednoczesnych to (rzekomo) szczególne przypadki uwagi, przy
czym relacja *pojęciowa* między tymi dwoma hierarchiami nie jest zbyt jasna, dlatego te dwie
hierarchie, chociaż dotyczą tego samego systemu poznawczego, są (raczej) oddzielne (jak dwa rosnące
osobno drzewa).

Za każdym razem chodzi w tym wszystkim (między innymi) o *ekonomię środków*, którą zapewnia nam taki
czy inny rodzaj *hierarchii abstrakcji* albo, równoważnie, hierarchii specjalizacji, gdzie te
hierarchie abstrakcyjnych pojęć stosujemy w sposób, który można rozumieć jako pewien rodzaj
*wieloznaczności*. A te hierarchie mają najczęściej strukturę posetu!

W dodatku jest jeszcze jeden, najgłębszy powód, dla którego posety odgrywają *kluczową* role w
*każdej* teorii psychologicznej: żeby można było mówić o zachowaniu, trzeba wprowadzić pojęcia
*celu* i *poprawnego* albo *lepszego* i *gorszego* sposobu działania, a to się *formalnie* sprowadza
do *wyboru relacji porządku*. Nie ma po prostu czegoś takiego jak rodzaj zachowania, który nie jest
określony przez jakąś normę wykonania czy spójności, ponieważ zachowania to takie działania
fizyczne, które z perspektywy obserwatora zewnętrznego mają jakiś *sens*.

Właściwie można wręcz powiedzieć, że wszędzie tam, gdzie "mamy" jakiś porządek albo hierarchie, tam
"mamy" jakiś sens, a wszędzie tam, gdzie dostrzegamy jakiś sens, widzimy też jednocześnie pewnego
rodzaju porządek albo hierarchie (często nie zdając sobie z tego sprawy). I oczywiście jest również
i tak, że wszędzie tam, gdzie obowiązuje jakaś logika, tam mamy pewien porządek (dowiedlności), a
więc też pewien ─ być może początkowo nieuchwytny i nieprzyjaźnie abstrakcyjny ─ sens.

A przy okazji, czy zauważyłaś, że skorzystaliśmy z definicji klasy typów, żeby wyrazić formalnie
pojęcie porządku, i skorzystaliśmy w tym celu z hierarchii klas, która jest sama przykładem tego
rodzaju porządku? W dodatku, ponieważ skorzystaliśmy z hierarchii klas w tym *celu*, można
powiedzieć, że *unosił się nad tym wszystkim pewien porządek albo sens*, polegający na tym, że
zrobiliśmy to wszystko, ponieważ *o coś nam chodziło*. Matematyzacja psychologii i psychologizacja
matematyki to jeden i ten sam proces. Może jeszcze raz:

Porządki to po prostu *hierarchie*.

Klasy typów, tak jak zwyczajne pojęcia w języku naturalnym, tworzą hierarchie wyznaczone przez
relacje specjalizacji lub uogólnienia (`extends`).

Porządek to również pewne abstrakcyjne pojęcie, które można wyrazić za pomocą określonej klasy,
takiej jak nasz `Poset`. W ten sposób pewna konkretna klasa (`Poset`) wyraża pewną fundamentalną
własność struktury wszystkich klas, czyli to, że tworzą hierarchię klas / pojęć.

Wykazywanie, że jakaś konkretna struktura pasuje do wzorca wyrażonego za pomocą klasy `Poset` polega
na stosowaniu logiki, a przecież logika to również pewien porządek, wyznaczony przez relacje
dowiedlności między zdaniami.

To *wszystko* są struktury służące określonym zadaniom czy celom albo realizacje pewnych celów, a
*wszędzie* tam, gdzie mamy jakieś zadanie albo cel, mamy też pewien porządek, wyrażający to, które
potencjalne rozwiązania są lepsze od których.

Czy zaczynasz dostrzegać, jak to wszystko jest uporządkowane na wiele różnych sposobów i z
rozmaitych stron? W dodatku te uporządkowania wcale nie są własnościami drugorzędnymi.

Jeżeli nie jest jeszcze jasne, że to ma wiele wspólnego z psychologią, proponuję przemyśleć taki
przykład: Żeby można było w ogóle mówić o zachowaniu na przykład klasyfikowania słów na rzeczowniki
i przymiotniki (albo o *jakimkolwiek* innym rodzaju zachowania), trzeba jawnie lub niejawnie
wprowadzić relację porządku na zbiorze *sposobów reagowania na bodźce*. A to dlatego, że z
perspektywy obserwatora to zachowanie po prostu *polega na reagowaniu w określony sposób*, to jest
raczej *poprawnie*, czyli "lepiej", niż raczej błędnie, czyli "gorzej", a zatem mamy tutaj pewnego
rodzaju bycie-bardziej-jakimś-niż (akurat tutaj poprawnym), czyli porządek. Dosłownie *cały*
charakter tego rodzaju zachowania jako takiego wyraża się w tym, co w danym kontekście znaczy
reagować lepiej albo gorzej. Wypada więc chyba stwierdzić, że pojęcie posetu powinno się znaleźć w
repertuarze środków każdego psychologa (meta)teoretyka, prawda?

A te literki? Przecież to jest *kluczowe*, że one są jedna *za* drugą, że jakieś słowo jest *za*
jakimś innym słowem, zdanie występuje *po* zdaniu, i akapity się pojawiają *po* jakiś innych (być
może pustych) akapitach. Wydaje mi się teraz jednak, że to po pierwsze było trochę za długie (i tu
porządek) jak na po pierwsze.

Po drugie (i tutaj też jest porządek), możemy teraz udowadniać twierdzenia dotyczące posetów *zanim*
skonstruujemy jakiekolwiek instancje ─ czyli zobaczymy albo rozpoznamy konkretne przykłady ─ tej
klasy. Na przykład, twierdzenie `init_is_unique` mówi, że każde dwa termy, które, każdy z osobna, są
"w relacji posetowej" do każdego innego termu, są równe (przypomniał Ci się może obiekt
początkowy?).

Dowód wymaga tylko skorzystania z antysymetryczności, bo skoro `x` jest w relacji posetowej względem
każdego termu, co można by zapisać (nie całkiem po Leanowemu) jako ...

`przesłanka1: ∀ z, x ≤ z`

i `y` tak samo, co można by zapisać jako ...

`przesłanka2: ∀ z, y ≤ z`,

... to `x` i `y` są w takiej relacji wobec siebie nawzajem, na oba możliwe sposoby:

`przesłanka1 y : x ≤ y`

`przesłanka2 x : y ≤ x`

Czy widzisz już, jak bardzo ten *formalny* zapis jest w sumie *naturalny*? A wobec tego `x` i `y`
spełniają oba poprzedniki implikacji wyrażającej wlasność antysymetryczności (czasami warto
spróbować sobie samemu objaśnić dowód w języku naturalnym), czyli `x` i `y` są równe:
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

/-
Zadanie 1: Ponieważ w tym skrypcie pojawiło się przede wszystkim sporo nowych *pojęć* i zastosowań
*pozamatematycznych*, Twoim zadaniem jest zrobić sobie z tego wszystkiego jakieś notatki i
zaplanować *odłożoną w czasie* (na przykład na następny dzień) i *generatywnną* (czyli najpierw bez
zaglądania do skryptu czy notatek, najlepiej *pisząc*, co pamiętasz, *całymi zdaniami*) powtórkę.

Chodzi o powtórzenie wiedzy dotyczącej: relacji (na przykład binarnych <a predykatów>), zwrotności,
przechodniości, symetryczności, antysymetryczności, praporządku, porządku, klas typów, instancji i
dziedziczenia. A także o przykłady i role porządków ─ czyli hierarchii lub ocen ─ w matematyce, w
teoriach psychologicznych, i w życiu.
-/
