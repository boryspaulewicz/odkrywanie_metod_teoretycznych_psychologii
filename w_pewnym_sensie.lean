----------------------------------------------------------------------------------------------------
-- W PEWNYM SENSIE (albo wieloznaczność i polimorfizm ad hoc)
--
--                                                                   - What's the point of thinking?
--
--                                                                                        Kanye West


/-
Pogadamy sobie tym razem o sprawach, bez których trudno by nam było sensownie zapanować nad
wnioskowaniem przyczynowym, statystycznym i *psychologicznym*, a także nad różnymi innymi ważnymi
sprawami. Za to w trakcie którejś *aktywnej powtórki* (zakładam, że Ci się zdarzają) właśnie tego
skryptu być może zaczniesz na dobre czuć, że nabierasz już metateoretycznego, teoretycznego,
matematycznego, metamatematycznego i programistycznego rozpędu.

Zrobimy porządki.

Porządek to *relacja binarna*, czyli *predykat dwuargumentowy*, na przykład, dotyczący (znowu) liczb
naturalnych:
-/

axiom N : Nat → Nat → Prop -- `N` to tym razem skrót od "Nie mniej jakieś niż"

-- O jakiego rodzaju bycie nie-mniej-jakieś-niż by tu nie chodziło, jeżeli ta relacja ma pasować do
-- takiej charakterystyki, *każda* liczba naturalna powinna być taka względem *samej siebie*. Tą
-- własność relacji nazywamy *zwrotnością*:

axiom N.refl : ∀ n : Nat, N n n -- `refl` to skrót od "reflexivity"

/-
Własność zwrotności pełni tu rolę o tyle szczególną, że ma w pewnym sensie charakter kosmetyczny.
Mam na myśli coś takiego: Gdy rozważamy relacje `≤` i `<` między liczbami, to one różnią się *tylko*
zwrotnością. Mówiąc dokładniej, w przypadku `≤` *każda* liczba jest w tej relacji do samej siebie, a
w przypadku `<` *żadna* nie jest, ale poza tym to jest *ta sama relacja*. Ponieważ w przypadku `<`
nie tylko *nie wszystkie* elementy wchodzą w tą relację same ze sobą, ale dokładnie *żaden* element
nie wchodzi w tą relację sam ze sobą, mówimy nie tylko, że `<` *nie jest zwrotna*, ale mówimy też,
że jest *przeciwzwrotna*.

Jeżeli mamy jakąś relację i ona jest albo zwrotna, albo przeciwzwrotna, ale nie taka (pod tym
względem) "pomiędzy", to znaczy nie jest tak, że *niektóre* elementy są w tej relacji do siebie, a
inne nie, to zawsze możemy uzyskać jej odpowiednio przeciwzwrotny albo zwrotny odpowiednik (czy
będzie nam to ostatecznie odpowiadało? na to pytanie nie znam odpowiedzi) po prostu dodając
odpowiednią regułę ("`<` *lub równe*" albo "`≤` *i różne*"). Wtedy "obraz sytuacji", który ta
relacja "oddaje", pozostanie w zasadzie ten sam.

Ale jeszcze raz podkreślam, że to działa w ten sposób tylko dla relacji, które są albo zwrotne, albo
przeciwzwrotne, a dana relacja może nie być ani taka, ani taka (i wtedy nie będzie porządkiem). Na
przykład, relacja `{(a, a), (a, b)}` (domyślasz się już, o co chodzi w tym zapisie, prawda? to
zapisany w pewien sposób zbiór par uporządkowanych) nie jest ani zwrotna (bo brakuje pary `(b, b)`),
ani przeciwzwrotna (bo `(a, a)`), a więc to nie jest porządek (co jeszcze nie znaczy, że to jest
bałagan).

"Obraz sytuacji" zachowywany przez zmianę relacji ze zwrotnej na przeciwzwrotną albo odwrotnie
będzie "w zasadzie ten sam" w znaczeniu *technicznym*: Jeżeli do relacji takiej jak `<` dodamy
regułę "lub równe", to uzyskamy relację taką jak `≤`, a jeżeli do *uzyskanej w ten sposób* relacji
dodamy regułę "i różne", to uzyskamy dokładnie *wyjściową* relację `<`. Inaczej mówiąc, to
przekształcenie relacji w relacje jest *odwracalne*, a każde przekształcenie odwracalne zachowuje w
taki lub inny sposób wszystkie "informacje" zawarte w danej strukturze; inaczej nie byłoby
odwracalne.
-/

def mniejsza (m n : Nat) : Prop := m < n
def mniejsza_lub_równa (m n : Nat) : Prop := m ≤ n

-- Ta funkcja przerabia relację dodając warunek "lub `m = n`":
def uzwratnianie (relacja : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun (m : Nat) => fun (n : Nat) => (relacja m n) ∨ (m = n)
-- A ta funkcja dodaje warunek "i `m ≠ n`":
def odzwratnianie (relacja : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun (m : Nat) => fun (n : Nat) => (relacja m n) ∧ (m ≠ n)

/-
To tylko przykład ilustrujący, jak można udowodnić, że *w przypadku relacji takich jak `<` i `≤`* te
dwa przekształcenia *składają się w obie strony na identyczności*, czyli są względem siebie
*odwrotne*, czyli są *izomorfizmami* (tak tak, to nowe <i ważne> pojęcie). Tak jak przekształcenia
`+1` i `-1` na liczbach.

Tym, co widać poniżej, nie warto się stresować. Napisałem ten dowód tak, żeby służył głównie do
przechadzania się po nim (<nomen omen> kursorem) i oglądania zmieniającej się w trakcie tej
przechadzanki scenerii.
-/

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
No i oczywiście, żeby ta relacja była w jakimś sensie sposobem uporządkowywania liczb naturalnych,
musi być też *przechodnia* ("trans" to skrót od "transitive"):
-/

axiom N.trans : ∀ a b c : Nat, N a b → N b c → N a c

/-
(Możliwe, że zaczynasz już przeczuwać, jakie zabawy pojawią się prędzej czy później w związku z
etymologią słowa "przechodniość". I owszem, to będą zabawy, ale zdecydowanie nie tylko zabawy!)

*Wystarczy*, żeby relacja była zwrotna *i* przechodnia, żeby zasługiwała na nazwę *praporządek*, a
po angielsku *preorder*. Na przykład, relacje `<` i `≤` (`\le`), określone na liczbach naturalnych,
spełniają te wymagania, a więc są praporządkami. Akurat relacja `≤` na liczbach spełnia też inne
wymagania, na przykład, ...
-/

#check @Nat.le_or_ge -- `Nat.le_or_ge : ∀ (m n : Nat), m ≤ n ∨ n ≤ m`

-- ... ale tego, to znaczy porównywalności każdej pary termów (elementów) typu (zbioru), *nie*
-- wymagamy od *praporządku* (ani mu tego nie odmawiamy). *Nie* wymagamy też od praporządku
-- *antysymetrii*:

#check @Nat.le_antisymm -- `Nat.le_antisymm : ∀ {n m : Nat}, n ≤ m → m ≤ n → n = m`

-- Od dłuższego czasu zajmuje nas pewien (pra)porządek dotyczący formalnych zdań. Chodzi oczywiście
-- o niezwykle ważną w całej matematyce relację dowiedlności:

def D : Prop → Prop → Prop := fun p : Prop => fun q : Prop => p → q

/-
`D` jest relacją binarną, ponieważ jest funkcją dwuargumentową, która zwraca zdania. To, że pierwsze
dwa argumenty funkcji `D` muszą być zdaniami, nie ma tu nic do rzeczy.

Czy widzisz, że `D` (jak "Dowiedlność", czyli tutaj De facto, a Dokładniej z Definicji, `→`) to nie
tylko *relacja binarna na zdaniach*, czyli *dwuargumentowy predykat* (określony albo, jak mówią
niektórzy, "zadany") *na zdaniach*, ale również *działanie binarne na zdanich*?:
-/

#check D -- `D : Prop → Prop → Prop`

-- Bo `D` z każdej uporządkowanej pary zdań robi zdanie. To właśnie, to jest zgodność typu (dwóch)
-- argumentów i rezultatu, czyni `D` (zwykłym) działaniem (binarnym), takim jak `+` czy `×`. Dla
-- porównania, istniejące aksjomatycznie `N` to dwuargumentowy predykat na liczbach naturalnych,
-- czyli relacja binarna na liczbach naturalnych, bo `N` z każdej uporządkowanej pary liczb
-- naturalnych robi zdanie, ...

#check N -- `N : Nat → Nat → Prop`

-- ..., ale `N` nie jest (zwykłym) działaniem na liczbach naturalnych, bo `N` zwraca zdania, a nie
-- liczby naturalne. Z kolei na przykład `+` to *działanie* binarne na liczbach, ale *nie* relacja
-- binarna na liczbach (a więc też nie predykat), bo `m + n`, gdzie `m n : Nat`, nie jest *zdaniem*.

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
Jeżeli masz ochotę, zachęcam do skopiowania definicji `D` do osobnego pliku o rozszerzeniu ".lean"
(żeby edytor automatycznie uruchomił Leana w tle) i podjęcia próby samodzielnego udowodnienia tych
własności.

Każdy dowód implikacji `p → q` jest dowodem zachodzenia relacji dowiedlności `D` dla pary `(p, q)`
(oswajam Cię przy okazji z alternatywną notacją dla par) i vice versa. W zasadzie nie mówimy tu nic
innego jak to, że zamiast *pisać* `→` *między dwoma zdaniami*, możemy równie dobrze *pisać* `D`
*przed dwoma zdaniami*, i to będzie, *niezależnie od wybranej pisowni*, relacja (co najmniej)
zwrotna i przechodnia. A więc relacja dowiedlności to praporządek.

Można więc powiedzieć, że w pewnym sensie (there is a sense in which) istnieje relacja praporządu na
zdaniach. To zdecydowanie *nie jedyny* taki *sens*. Na przykład, relacja ...
-/

def D' (p q : Prop) : Prop := q → p -- uwaga, strzałka implikacji jest tu skierowana w drugą stronę!

-- ... to też praporządek (tym razem w notacji "bardziej matematycznej"):

-- zwrotność
example : ∀ p : Prop, D' p p                       := fun p : Prop => fun hp : p => hp
-- przechodniość
example : ∀ p q r : Prop, D' p q → D' q r → D' p r := sorry -- zadanie?

-- I to też jest, cokolwiek "patologiczny", bo "ignoruje" drugi argument, ale jednak praporządek,
-- bo, jak by na to nie patrzeć, spełnia wszystkie wymagania:

def D'' (p _ : Prop) : Prop := p → p
-- zwrotność
example : ∀ p : Prop, D'' p p := fun _ => id
-- przechodniość
example : ∀ p q r : Prop, D'' p q → D'' q r → D'' q r := by
  intro p q r
  simp -- to taka taktyka "wytrych" (dlatego nie polecam jej używać początkującym)

/-
Jak widać, (formalne) zdania można uporządkować na różne sposoby, nawet gdy ograniczymy się tylko do
porządków opartych w jakiś sposób na dowodach implikacji. A dlaczego tak jest, że na różne? Po
prostu dlatego, że relacje, a ogólnie predykaty, *definiujemy jak chcemy*. Bo *wszystkie* relacje,
predykaty i aksjomaty to *wybory językowe* (najczęściej odzwierciedlajace nasze Pomysły Pojęciowe).

*Dowód* zachodzenia relacji dla konkretnej pary termów musi spełniać pewne wymagania, zależne od
definicji relacji, a więc *dowód* nie jest arbitralny, ale *charakter* relacji (albo predykatu) jest
ograniczony tylko przez naszą wyobraźnię (i <niezwykle skromne, skoro pozwalają sformalizować całą
matematykę> wymagania składniowe języka teorii typów). Jeszcze dodam, że wbrew pozorom nierzadko
jest tak, że jesteśmy niemal zmuszeni, żeby pewne relacje zapisywać "odwrotnie", tak jak w
przykładzie `D'` (bo w matematyce z konieczności roi się od luster).

Oczywiście, zależnie od kontekstu pewne relacje czy predykaty mogą się wydawać narzucające się,
intuicyjne, podstawowe, naturalne, czy kanoniczne, a inne zdecydowanie nie, ale to wynika *tylko* z
powszechności pewnych *naszych problemów, przyzwyczajeń i preferencji*, albo z *zastosowań* tego lub
owego, które *nas interesują*. Tak jak orzeczenia możemy wymyślać do woli, tak też predykaty i
relacje (i aksjomaty) możemy wymyślać do woli. Co więcej, ponieważ relacje, predykaty i aksjomaty to
nasze wybory, w praktyce tego rodzaju struktury formalne zależą przede wszystkim od naszych *celów*.

Jak już je sobie i jakimś potencjalnym innym zmyślimy, możemy zacząć rozwijać teorię dotyczącą tych
relacji, predykatów, czy aksjomatów. I wtedy zwykle najwygodniej jest pisać mniej więcej taką
półformalną prozą:

"Niech `R` będzie praporządkiem określonym na zbiorze `Z`, to znaczy, niech `R` będzie relacją
zwrotną (`∀ x ∈ Z, R x x`) i przechodnią (`∀ x y z ∈ Z, R x y → R y z → R x z`). Wtedy ... <i tu
wprowadzamy ewentualne kolejne definicje i udowadniamy rozmaite twierdzenia dotyczące praporządków>"

Zauważ, że tu jest celowo mowa o *jakimś* zbiorze `Z`. W tym sposobie pisania, myślenia i uprawiania
matematyki chodzi o to, żeby można było używać twierdzeń i definicji dotyczących praporządków w
najrozmaitszych kontekstach i do najrozmaitszych struktur. Dlatego zaczynamy od *jakiejś* relacji
spełniającej określone wymagania, określonej na *jakimś* zbiorze. To *użytkownik teorii* ma sobie
ostatecznie sam znaleźć *przykłady zastosowań*, sprawdzając najpierw, czy w danej sytuacji ma
faktycznie do czynienia z praporządkiem. Dokładnie tak, jak użytkownik biblioteki programistycznej
trafia czasami na problemy, które może rozwiązać takimi albo innymi narzędziami programistycznymi
dostępnymi w tej bibliotece, a pacjent czy klient korzystający z pomocy terapeutki stosującej DBT ma
sobie do pewnego stopnia sam znaleźć sposoby korzystania z umiejętności, których bogaty zestaw
oferuje to podejście.

Niestety, ani naszych aksjomatów dotyczących `N`, ani defincji `D`, `D'` i `D''` (no tak, to nie
jest najlepsza notacja) nie możemy używać w taki sposób, jak w zacytowanym powyżej fragmencie
matematycznej prozy. Lean nie ma wbudowanego mechanizmu traktowania *aksjomatów* jak *parametrów*,
czyli uzmienniania tego, co definicyjnie stałe. Dlatego teorie aksjomatyczne formalizujemy w Leanie
najczęściej inaczej, korzystając z *klas typów*, *syntezy instancji* i *polimorfizmu ad hoc*.

To może od razu dodam, uprzedzając ewentualne wątpliwości, że to nie są jakieś tam ezoteryczne i
mroczne konstrukcje programistyczne, mające znaczenie wyłącznie dla zawodowych informatyków, tylko
coś blisko związanego z naszym codziennym życiem i myśleniem. Nie mówiąc już o tym, jak
fundamentalną rolę takie struktury pełnią w teoriach naukowych.
-/

----------------------------------------------------------------------------------------------------
-- KLASY TYPÓW, INSTANCJE I DZIEDZICZENIE, SYNTEZA INSTANCJI I POLIMORFIZM AD-HOC

class Preorder (Z : Type) where
  R : Z → Z → Prop
  refl  : ∀ x : Z, R x x
  trans : ∀ x y z : Z, R x y → R y z → R x z

/- Porównajmy może ten zapis z przytoczonym wcześniej fragmentem półformalnej prozy matematycznej:

"Praporządek na zbiorze `Z` to taka ...

`class Preorder (Z : Type) where`

... relacja binarna `R` określona na tym zbiorze,

`R : Z → Z → Prop`

... która jest zwrotna (`∀ x ∈ Z, R x x`) ...

`refl  : ∀ x : Z, R x x`

.. i przechodnia (`∀ x, y, z ∈ Z, R x y → R y z → R x z`)"

`trans : ∀ x y z : Z, R x y → R y z → R x z`

Bliziutko, prawda? Nazwy pól, czyli tutaj `R`, `refl` i `trans`, wybieramy (niemal) jak chcemy. Czy
widzisz, że byłoby trudno w pełni formalizować tego rodzaju wypowiedzi w bardziej zwięzły, elegancki
i naturalny sposób?

To właśnie jest definicja pewnej *klasy* (typów). Każdą taką definicję można rozumieć jako *ogólne*,
zwykle wieloaspektowe *pojęcie*. No to chyba raczej coś takiego może się do czegoś tam potencjalnie
przydać dosłownie w jakimkolwiek psychologicznym (meta)teoretyzowaniu, co nie?

*Pola składowe* (albo po prostu pola albo składowe) klasy to własności, które musi w jakiś sposób
spełniać (albo "wypełniać") każda jej *instancja*, czyli przypadek szczególny albo przykład. Zwracam
uwagę, że własności danej klasy mogą być określone w kategoriach jej innych własności i wtedy
pojawiają się typy zależne. Na przykład, własności zwrotności i przechodniości, które są wyrażone
przez *typy* określonych pól, dotyczą (ewentualnej) *wartości* pola `R`, a więc *typy* tych pól
*zależą* od *wartości* tego pola.

Sam fakt, że coś można (poprawnie) *zapisać jako* instancję danej klasy, stanowi już *dowód*, że to
coś *spełnia wymagania* zawarte w definicji tej klasy, czyli *pasuje* do tego abstrakcyjnego
*wzorca*, czyli, że *w dany sposób* (there is a sense in which) to coś *jest* tym, co charakteryzuje
albo wyraża dana klasa. Na przykład, w ten sposób uzyskujemy formalny dowód (bo Lean nie zgłasza
błedów), że relacja `≤` na liczbach naturalnych jest praporządkiem:
-/

instance : Preorder Nat where
  R := Nat.le -- to "oficjalna" nazwa relacji `≤` na liczbach naturalnych w Leanie
  refl := Nat.le_refl -- to nazwa dowodu zwrotności tej relacji
  trans := by intro x y z; exact Nat.le_trans -- `Nat.le_trans` to dowód przechodniości `≤`
  -- używam tu `intro` i `exact` zamiast po prostu napisać `:= Nat.le_trans`, bo akurat funkcja /
  -- twierdzenie `Nat.le_trans` ma parametry implicitne

/-
Niby bezbłędność tej instancji nie jest twierdzeniem, bo nie ma tu słowa kluczowego `theorem`, ale
de facto to jest twierdzenie, ponieważ *poprawność składniowa* tej instancji jest niewątpliwie
*faktem potwierdzającym formalnie pewne zdanie*.

To może jeszcze dwa przykłady:
-/

-- Ten praporządek *zachodzi* między (jakimiś / zmiennymi) zdaniami `p` i `q` (w tej kolejności)
-- wtedy i tylko wtedy, gdy zdanie `p → q` *ma dowód*:
instance : Preorder Prop where
  R := fun p : Prop => fun q : Prop => p → q
  refl := by intro x; exact id
  trans := by intro x y z hxy hyz hx; exact hyz (hxy hx)

-- Dziwne, ponieważ tutaj znajdujemy Się po drugiej stronie lustra. Ale skoro odwrócenie
-- *wszystkich* strzałek to *wierne* lustrzane odbicie, to jest *w istocie* to samo, co wyżej:
instance : Preorder Prop where
  R := fun p : Prop => fun q : Prop => q → p
  refl p := fun hp => hp -- tak też można
  -- trochę to skomplikowałem dla celów dydaktycznych:
  trans := by intro x y z hyx hzy hz; apply hyx; apply hzy; assumption

/-
Widzimy więc, po raz kolejny, że z relacji dowiedlności można zrobić praporządek na co najmniej dwa
sposoby. Być może jest już dla Ciebie w tym momencie jasne, że różnych sposobów "zrobienia" czy
raczej *zobaczenia w tym lub owym* tego rodzaju relacji może być (czasem nawet nieskończenie) wiele.
Mamy tu zatem do czynienia z *mechanicznie kontrolowalną wieloznacznością*, na którą składają się:

- pewne pojęcie, potraktowane jako abstrakcyjnie rozumiana *struktura* albo *sposób opisu* albo
  *widzenia* czegoś albo *myślenia* o czymś

- *sposoby dopasowania* do tego (czasem samego) lub owego, czy zobaczenia w tym lub owym tej
  struktury

To w zasadzie nic innego jak *dopasowywanie* (zwykle parametrycznego) *wzorca* albo "szablonu" czy
"schematu" do różnych przypadków szczególnych. Bo przecież właśnie na tym polega stosowanie
wszelkich pojęć. Klasa typów to taki szablon, który możemy próbować przykładać do przeróżnych rzeczy
i sprawdzać, czy do tych rzeczy w taki czy inny sposób pasuje. Czyli to jest stosowanie pojęć do
*wstępnego* scharakteryzowania jakiejś "sytuacji", i tak jak w przypadku stosowania pojęć, ważne
jest między innymi to, że zwykle możemy te same wzorce dostrzegać w tym samym czymś na więcej niż
jeden sposób.

Przy okazji warto zauważyć, że to jest również w pewnym sensie *wieloznaczność dualna* względem tej,
z którą spotkaliśmy się w skrypcie pO dRUGIEJ sTRONIE. Wtedy chodziło głównie o to, że ...

- można zobaczyć różne rzeczy *w* tej samej strukturze *formalnej* (jak w lustrze)

... a teraz chodzi o to, że ...

- można zobaczyć różne rzeczy *przez* tą samą strukturę formalną (jak przez okulary)

... albo za jej pomocą, albo - niemal dosłownie - *w ramach* tej samej struktury (albo perspektywy).
Tutaj na przykład przekonaliśmy się, w jaki sposób różne "zestawy elementów" dają się "zobaczyć"
jako pasujące do "ram" określonych przez (powiązane ze sobą <bo tam są typy zależne>) własności,
wyrażone za pomocą definicji klasy `Preorder`.

Swoją drogą, czy jest już dla Ciebie jasne, że (abstrakcyjnie rozumiane) lustro jest (w
abstrakcyjnym sensie) lustrzanym odbiciem (abstrakcyjnie rozumianych) okularów?

Za wcześnie? A, to przepraszam.

Zgodnie z interpretacją, że klasy (typów) są jak definicje *abstrakcyjnych pojęć*, możemy robić
również takie rzeczy (niebawem wyjaśnię, jak działa słowo kluczowe `extends`):
-/

class Poset (typ : Type) extends Preorder typ where
  antisymm : ∀ x y : typ, R x y → R y x → x = y

/-
*Częściowy porządek*, czyli taki jak na przykład w domu ─ nazywany też zwykle po prostu
*porządkiem*, bo to jest najczęściej występujący porządek w matematyce (a wobec tego zapewne też w
życiu) ─ to każda relacja praporządku, która jest dodatkowo antysymetryczna.

Wyrażenie `extends Preorder` mówi, że klasa `Poset` (to skrót od angielskiego "partially ordered
set") ma wszystkie pola klasy `Preorder`, czyli *dziedziczy* po tej klasie, czyli wszystkie posety
*są* preorderami (jako ich przypadki szczególne albo wersje wyspecjalizowane). A zatem `Preorder`
jako pojęcie różni się od `Poset`-u jako pojęcia tylko dodatkowym wymaganiem antysymetryczności.
Widzisz, jak bardzo *formalizm* pasuje tu znowu do objaśnienia w języku *naturalnym*?

Może to Ci ułatwi zapamiętywanie szczegółów (albo ogółów): Preorder to relacja taka jak `<`, a poset
to relacja taka jak `≤`, ale w obydwu przypadkach *nie* wymagamy, żeby wszystkie (uporządkowane)
pary termów danego typu były *porównywalne*. Na przykład, ...

-- `{R a b, R c d, R d e, R c e, R a a, R b b, R c c, R d d}`

... albo (bo czemu nie pisać w ten sposób, skoro wiadomo, o co chodzi) ...

-- `{(a, b), (c, d), (d, e), (c, e), (a, a), (b, b), (c, c), (d, d)}`

... albo ...

-- `{a → b, c → d → e}` + zwrotność + domknięcie ze względu na przechodniość (co znaczy, że trzeba
"dosypać" `c → e`)

... to (jeden i ten sam) poset (a więc to również preorder). W pierwszym przypadku ten poset został
zapisany jako *zbiór zdań prawdziwych*, a w pozostałych przypadkach został zapisany w sposób, który
można traktować jako zbiór zdań prawdziwych. Akurat w tym posecie `a` jest porównywalne tylko
(trywialnie, bo zwrotność) ze sobą i (mniej trywialnie) z `b`. Gdyby ten poset przedstawić za pomocą
takich *drzew*, że jeżeli `R x y`, to `x`  i `y` są połączone dokładnie jedną kreską, i `y` jest
narysowane nad `x`, to `a` i `b` byłyby końcami *osobnego* (i nieco osobliwego, bo złożonego z
jednej gałęzi) drzewa. A ponieważ, gdy liczą się tylko istnienie połączenia i relatywna wysokość, to
można wyrazić to samo za pomocą strzałek (traktując bycie źródłem jako odpowiednik bycia wyżej <albo
niżej>), to pojawił nam się, jako trzeci, (naturalny) sposób scharakteryzowania posetu za pomocą
*zbioru grafów skierowanych* (z ważnym zastrzeżeniem dotyczącym zwrotności i przechodniości).

Na razie widzimy, że klasy typów pozwalają na pewną *oszczędność w pisaniu definicji* (tutaj
`Poset`-u) i jawne kodowanie relacji bycia "specjalizacją" (równoważnie bycia uogólniem <bo
odwrócenie wszystkich strzałek w zasadzie nic nie zmienia>) między pojęciami (`extends` można
rozumieć właśnie jako bycie szczególnym przypadkiem albo podkategorią albo specjalizacją). To dużo,
ale ważniejsze jest to:

Po pierwsze, jeżeli udowodnimy jakieś twierdzenie dotyczące preorderów, to dzięki mechanizmowi
dziedziczenia to twierdzenie będzie automatycznie działało (*dosłownie* działało, bo to będzie
funkcja!) dla każdego posetu. Wystarczy je udowodnić *raz*, na najwyższym możliwym poziomie
ogólności. Właśnie tego rodzaju "potencjał ekonomii środków" jest jednym z głównych powodów, dla
których definicje matematyczne bywają (początkowo) niezbyt intuicyjne.

Chodzi w tym po prostu o znajdywanie takich perspektyw (czyli sposobów definiowania /
aksjomatyzowania), które sprawdzają się najlepiej na etapie rozwijania i stosowania teorii, czyli w
tym wypadku na etapie dowodzenia rozmaitych twierdzeń i rozwiązywania problemów matematycznych. W
programowaniu jest podobnie: Jeśli zechcemy napisać bibliotekę programistyczną, która będzie
umożliwiała na przykład rysowanie na ekranie punktów i odcinków, to będzie (znacznie) lepiej, jeśli
będziemy mogli napisać *jedną* procedurę na przykład do przesuwania albo obracania, która będzie
działała zarówno dla punktów jak i odcinków, a może nawet *wszelkich* przyszłych rodzajów struktur
geometrycznych, które zechcemy może kiedyś również traktować w tej bibliotece jak podstawowe czy
dane. W końcu my, ludzie, *rozumiemy*, co to *ogólnie* znaczy przesuwać *jakiś* obiekt w
przestrzeni.

Podobnie jest również w naszych kuchniach: W szufladach mamy głównie takie noże, którymi możemy
kroić lub smarować różne rzeczy, a noży wyspecjalizowanych, takich jak nóż do otwierania ostryg,
mamy tam mało, jeśli w ogóle mamy jakieś. Podobnie jest w życiu: nierzadko jest tak, że najchętniej
uczymy się lub szukamy takich *sposobów działania*, które są względnie *uniwersalne*. Nic więc
dziwnego, że bardzo podobnie mają się sprawy w przypadku tej jakby nie było de facto biblioteki
programistycznej, jaką jest kolekcja umiejętności, składających się na "metodologię" DBT. No i
akurat tam za umiejętność najbardziej podstawową uważa się uważność (musiałem).

No i tak samo jest w każdej *nauce*, ponieważ w naukach szukamy *ogólnych praw* i wyjaśnień
*możliwie uniwersalnych*. Na przykład, w psychologii mamy rozmaite hierarchie pojęć dotyczących
funkcji poznawczych: pamięć proceduralna i deklaratywna to specjalne przypadki pamięci trwałej, a
czujność, selekcja i wykonywanie zadań jednoczesnych to (rzekomo) szczególne przypadki uwagi
rozumianej ogólnie, przy czym relacja *pojęciowa* między tymi dwoma hierarchiami nie jest zbyt
jasna, dlatego te dwie hierarchie, chociaż dotyczą tego samego systemu poznawczego, są (raczej)
oddzielne, chociaż istnieją w tej samej przestrzeni pojęciowej, nazywanej psychologią poznawczą (jak
dwa rosnące osobno drzewa).

Za każdym razem chodzi w tym wszystkim (między innymi) o *ekonomię środków*, którą zapewnia nam taki
czy inny rodzaj *hierarchii abstrakcji* albo, równoważnie, hierarchii specjalizacji, gdzie te
hierarchie abstrakcyjnych pojęć stosujemy w sposób, który można rozumieć jako pewien rodzaj (nie
tylko niegroźnej, ale wręcz niezwykle korzystnej) *wieloznaczności*. I te hierarchie mają
zdecydowanie najczęściej strukturę posetu!

W dodatku jest jeszcze jeden, być może najgłębszy powód, dla którego właśnie posety odgrywają
*kluczową* role w *każdej* teorii psychologicznej: Żeby można było mówić o *zachowaniu*, a nie tylko
o jakimś procesie *fizycznym*, trzeba wprowadzić pojęcia *celu* i *poprawnego* albo *lepszego* i
*gorszego sposobu działania*, a to się *formalnie* sprowadza do *wyboru relacji porządku*. Nie ma po
prostu czegoś takiego, jak rodzaj zachowania, który nie jest określony przez jakąś normę wykonania
czy spójności, ponieważ zachowania to takie działania fizyczne, które z perspektywy obserwatora
zewnętrznego mają jakiś *sens*. A każdą taką normę można wyrazić formalnie, bez żadnej utraty jej
treści, jako pewien porządek.

Właściwie można wręcz powiedzieć, że wszędzie tam, gdzie "mamy" jakiś porządek albo hierarchie, tam
"mamy" jakiś sens, a wszędzie tam, gdzie dostrzegamy jakiś sens, widzimy też jednocześnie pewnego
rodzaju porządek albo hierarchie (często nie zdając sobie z tego sprawy). I oczywiście jest również
i tak, że *wszędzie* tam, gdzie obowiązuje *jakaś* logika, tam mamy też pewien porządek (między
innymi polegający na tak lub inaczej określonej dowiedlności), a więc też pewien ─ być może
początkowo nieuchwytny i nieprzyjaźnie abstrakcyjny ─ sens.

A przy okazji, czy zauważyłaś, że skorzystaliśmy z definicji klasy typów, żeby wyrazić formalnie
pojęcie porządku, i skorzystaliśmy w tym celu z hierarchii klas, która jest sama przykładem tego
rodzaju porządku? Co więcej, wykazaliśmy, że takie lub inne struktury są przykładami takich lub
innych rodzajów porządku, posługując się w tym celu dowiedlnościowym porządkiem logiki.

I wreszcie, ponieważ skorzystaliśmy z hierarchii klas i logiki w tym *celu*, to niewątpliwie można
powiedzieć, że nad tym wszystkim unosił się pewien porządek albo sens, polegający na tym, że
zrobiliśmy to wszystko, ponieważ *o coś nam chodziło*. Bo na tym, aksjomatycznie, polega każde
*robienie czegoś*.

Wygląda więc znowu na to, że matematyzacja psychologii i psychologizacja matematyki to jeden i ten
sam proces (oglądany z dwóch różnych stron).

Może jeszcze raz:

Porządki, a dokładniej posety, to po prostu *hierarchie*.

Klasy typów, tak jak pojęcia w języku naturalnym, tworzą hierarchie wyznaczone przez relacje
specjalizacji czyli (sic!) uogólnienia (oznaczane za pomocą słowa kluczowego `extends`).

Porządek inaczej hierarchia to również pewne abstrakcyjne pojęcie, które można wyrazić za pomocą
określonej klasy, takiej jak nasz `Poset` albo `Preorder`. W ten sposób pewna konkretna klasa wyraża
pewną fundamentalną własność struktury wszystkich klas, polegającą na tym, że klasy / pojęcia tworzą
hierarchie klas / pojęć.

Wykazywanie, że jakaś konkretna struktura pasuje do wzorca wyrażonego za pomocą klasy `Poset`,
polega na stosowaniu logiki, a logika to też pewien porządek, przede wszystkim ten wyznaczony przez
relację dowiedlności między zdaniami.

To *wszystko* są struktury służące określonym zadaniom czy celom albo realizacje pewnych celów
(inaczej byśmy się nimi nie *zajmowali*), a *wszędzie*, gdzie mamy jakieś zadanie albo cel, tam mamy
też pewien porządek, wyrażający to, które z dostępnych sposobów działania albo reagowania są lepsze
od których. Na przykład, które rozwiązania są poprawne, a które są błędne.

Czy zaczynasz już widzieć, że to wszystko jest uporządkowane na wiele sposobów i z rozmaitych stron?
W dodatku te uporządkowania nie są własnościami drugorzędnymi.

Jeżeli nie jest jeszcze jasne, że to ma wiele wspólnego z psychologią, proponuję przemyśleć taki
przykład: Żeby można było w ogóle mówić o zachowaniu na przykład klasyfikowania słów na rzeczowniki
i przymiotniki (albo o *jakimkolwiek* innym rodzaju zachowania), trzeba jawnie lub niejawnie
wprowadzić relację porządku na zbiorze *sposobów reagowania na bodźce*. A to dlatego, że z
perspektywy obserwatora to zachowanie po prostu *polega na reagowaniu w określony sposób*, to jest
*raczej poprawnie*, czyli "lepiej", niż raczej błędnie, czyli "gorzej". Mamy więc pewnego rodzaju
bycie-bardziej-jakimś-niż (akurat tutaj poprawnym), czyli porządek. Dosłownie *cały* charakter tego
rodzaju zachowania *jako takiego* wyraża się w tym, co w danym kontekście znaczy reagować lepiej
albo gorzej. Wypada więc chyba stwierdzić, że pojęcie posetu powinno się znaleźć w repertuarze
środków każdego psychologa (meta)teoretyka, prawda?

A te literki? Przecież to jest *kluczowe*, że one są jedna *za* drugą, że jakieś słowo jest *za*
jakimś innym słowem, że zdanie występuje *po* jakimś zdaniu, a akapity pojawiają się *po* jakiś
innych (być może pustych) akapitach. Wydaje mi się teraz jednak, że to po pierwsze było trochę za
długie (i tu też jest pewien porządek) jak na po pierwsze.

Po drugie (i tutaj jest pewien porządek), możemy teraz udowadniać twierdzenia dotyczące posetów
*zanim* skonstruujemy jakiekolwiek instancje, czyli zanim "zobaczymy" albo "rozpoznamy" konkretne
przykłady tej klasy. W szczególności, twierdzenie `init_is_unique` mówi, że każde dwa (każde, a więc
niekoniecznie różne) termy, które, każdy z osobna, są "w relacji posetowej" do każdego termu, są
równe (przypomniał Ci się może obiekt początkowy?).

Dowód wymaga tylko skorzystania z antysymetrii, bo skoro `x` jest w relacji posetowej względem
każdego termu, co można by zapisać (nie całkiem po Leanowemu) tak ...

`(1) przesłanka1: ∀ z, x ≤ z`

... i `y` tak samo, co można by zapisać tak ...

`(2) przesłanka2: ∀ z, y ≤ z`,

... to `x` i `y` są w takiej relacji wobec siebie nawzajem (w ramach powtórki zwracam uwagę, że w
przypadku tych aplikacji ważne jest obliczenie czy przekształcenie na poziomie typu, a nie
obliczenie wyniku):

`(3) przesłanka1 y : x ≤ y`

`(4) przesłanka2 x : y ≤ x`

Czy widzisz już, jak bardzo ten *formalny* zapis jest w sumie *naturalny*? Dosłownie *stosujemy*
tutaj ogólne przesłanki (`1` i `2`) do konkretnych przypadków (`x` i `y`).

Na mocy `(3)` i `(4)` termy (hipotetyczne) `x` i `y` spełniają oba poprzedniki implikacji
wyrażającej antysymetrię (czasami warto spróbować sobie samemu objaśnić dowód w języku naturalnym),
z czego wynika natychmiast, że `x` i `y` są równe:
-/

-- zaraz wyjaśnię, o co chodzi z tymi nawiasami kwadratowymi
theorem init_is_unique (typ : Type) [p : Poset typ] : -- to są parametry tego twierdzenia
  ∀ x y : typ, ((∀ z : typ, p.R x z) → (∀ z : typ, p.R y z) → x = y) := by -- a to udowodnione zdanie
    intro x y h1 h2
    exact Poset.antisymm x y (h1 y) (h2 x)

-- Kontynuując wątek kluczowych zalet klas typów, po trzecie: Znasz już notację dla parametrów
-- implicitnych, prawda? Na przykład, ...

-- `def nazwa_stałej ... {term : Typ} ...`

-- ... można czytać jako: Lean, domyśl się się wartości parametru `term` automatycznie z kontekstu
-- zastosowania stałej `nazwa_stałej`, żebym nie musiała pisać wszystkich argumentów, skoro niektóre
-- bywają oczywiste. Z kolei zapis ...

-- `[p : Poset typ]`

-- ... czytamy jako: Lean, *gdy zajdzie taka potrzeba*, znajdź mi *ostatnio zdefiniowaną* instancję
-- klasy `Poset`, do której w ciele tej funkcji będę się odnosiła za pomocą nazwy `p`, i to ma być
-- instancja posetu dla typu `typ`, a ja tymczasem będę tu teraz rozwijać teorię, udowadniając
-- rozmaite prawdy na temat *jakiegoś* posetu określonego na bliżej nieokreślonym typie `typ`.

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
  -- Lean nie grymasi, bo skonstruowaliśmy poset dla typu `Nat`. W dodatku na *dwa* sposoby, co
  -- znaczy, że tutaj Lean *nie* korzysta z tego pierwszego.

/-
Zadanie 1: Ponieważ w tym skrypcie pojawiło się przede wszystkim sporo nowych *pojęć* i zastosowań
*pozamatematycznych*, Twoim zadaniem jest zrobić sobie z tego wszystkiego jakieś notatki i
zaplanować *odłożoną w czasie* (na przykład na następny dzień) i *generatywnną* (czyli najpierw bez
zaglądania do skryptu czy notatek, najlepiej *pisząc*, co pamiętasz, *całymi zdaniami*) powtórkę.

Chodzi o powtórzenie wiedzy dotyczącej przede wszystkim: relacji (na przykład binarnych <a
predykatów>), (przeciw)zwrotności, przechodniości, (anty)symetryczności, (pra)porządku, klas typów,
instancji, dziedziczenia i izomorfizmów. A także o przykłady i role porządków ─ czyli hierarchii lub
ocen ─ w matematyce, w teoriach psychologicznych, i w życiu.

Zadanie 2: Czy (wiesz, że) wszystko (jest u Ciebie na wiele sposobów w jakimś) porządku? Żeby się
przekonać, jak często i na jak wiele sposobów porządkujemy, najczęściej automatycznie i niezbyt
świadomie, co tylko się da, spróbuj przeczytać ten skrypt, szukając w nim zarówno porządków
wyrażonych jawnie, jak i tych wyrażonych niejawnie. Na przykład, gdy mówimy o tym, że coś jest
później albo wcześniej niż coś innego, jest większe albo mniejsze, jest bliżej albo dalej, jest za,
przed albo ponad czy pod, jest dobre, złe, fałszywe, prawdziwe, właściwe lub niewłaściwe, stowowne,
odpowiednie, lepsze lub gorsze, zwodnicze, nikczemne, lub podłe, zachwycające, obłędne, lub modne,
to mamy do czynienia z jakimś porządkiem. Wystarczy, że pojawi się jakakolwiek własność
*stopniowalna*, i to mogą być tylko *dwa* stopnie, taka jak (nie<do>)pasowanie, i też będzie
chodziło o porządek.

A jaki jest w pewnym sensie najbardziej wzorcowy, paradygmatyczny, czy może kanoniczny, bo
*najmniejszy nietrywialny* porządek? To oczywiście porządek dwuelementowy, ze względu na który te
dwa elementy są różne, i jeden jest większy albo późniejszy niż drugi:

--                                               `→`

Porządkowanie jest jak okulary, które mamy cały czas na nosie, i bez których bylibyśmy bezradni i w
pewnym sensie ślepi. W szczególności, bez zdolności do porządkowania rzeczywistości, nie bylibyśmy w
stanie ani *doświadczać sensowności* (= dlategować i pocosiować) ani *działać celowo* (= błądzić).
Formalna teoria porządków to wobec tego (i z tej perspektywy) coś w rodzaju mechanicznej samowiedzy
na temat fundamentalnych aspektów naszego postrzegania i działania.
-/
