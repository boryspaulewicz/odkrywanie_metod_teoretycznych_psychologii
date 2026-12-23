/-
To jest skrócona wersja pierwszego skryptu, która ma ułatwiać powtarzanie materiału.

*Teoria typów* to teoria *syntaktyczna*, to znaczy, określająca reguły tworzenia (mówimy też
"wyprowadzania") wyrażeń, a nie ich sens; sens(y) nadajemy wyrażeniom jak chcemy!

Poprawne wyrażenia w teorii typów to tak zwane *termy*. Każdy term ma unikalny *typ* (`1 : Nat`), a
każdy typ jest termem jakiegoś typu (`Nat : Type`). Typy zawierające strzałkę (`Nat → Nat`) to typy
*funkcji*.

Wyrażenie `x` jest termem wtedy i tylko wtedy, gdy można zapisać *osąd* (albo "osąd typowania") o
postaci ...

`Γ ⊢ x : A`

... gdzie `Γ` to *konekst*, który jest skończoną (i być może pustą) *listą deklaracji zmiennych*,
`⊢` to symbol wyprowadzalności, inaczej derywowalności, a `A` jest typem termu `x` (i również
termem). Na przykład, używając reguł składniowych teorii typów można skonstruować osąd będący
konstrukcją uogólnionej identyczności:

`[typ : Type] ⊢ (fun (term : typ) => term) : typ → typ`

Leanie automatycznie sprawdza poprawność osądów, a my możemy korzystać z tej funkcjonalności między
innymi tak:
-/

-- Przykład osądu w Leanie. Nie ma sygnału o błędzie, a zatem osąd jest poprawny. Kolejność w jakiej
-- zapisujemy poszczególne części osądu jest tutaj taka a nie inna, żeby pasowała do struktury
-- typowych definicji:
example (typ : Type) : typ → typ := (fun (term : typ) => term)

/-
Abstrahowanie = robienie z czegoś funkcji czegoś = parametryzowanie = uzmiennianie, które odpowiada
dokładnie przestawialności głównego dwukropka w Leanie, jest odwracalne. Na przykład, osąd ...

`[typ : Type] ⊢ (fun (term : typ) => term) : typ → typ`

... można przekształcić przez abstrahowanie w osąd ...

`[] ⊢ (fun (typ : Type) => (fun (term : typ) => term)) : (typ : Type) → (typ → typ)`

... jak również, cofając krok abstrahowania, w osąd "źródłowy" ...

`[typ : Type, term : typ] ⊢ term : typ`

Teoriotypowe ("de")abstrahowanie jest formalnym odpowiednikiem różnicy między wypowiedziami w
rodzaju
...

"Niech `m` będzie liczbą naturalną. Wtedy ..."

... gdzie słowo "Niech" zapowiada kontekst, który jest mniej lub bardziej wyraźnie oddzielony od
fragmentu wypowiedzi dotyczącej jakiejś konstrukcji, a wypowiedziami w rodzaju ...

"Z każdej liczby naturalnej `m` można zrobić ..."

... w których parametryczność czy "zmiennościowość" jest jakby całkowicie wbudowana w opis
konstrukcji (będącej de facto funkcją skonstruowaną w języku naturalnym!). Ponieważ tak rozumiane
abstrahowanie jest odwracalne, różnica jest w zasadzie kosmetyczna.

`#check` *podaje typ* wyrażeń typowalnych:
-/

#check 1 -- `1 : Nat`
-- `example` pozwala *sprawdzić, czy określony typ pasuje do określonego termu*:
example : Nat := 1
-- `#eval` "oblicza" wartość termu:
#eval 1 + 1 -- `2`

-- Funkcja `Nat.succ` zwraca następną liczbę naturalną:
#check @Nat.succ -- `Nat.succ : Nat → Nat`
#eval Nat.succ 1 -- `2`

-- To *definicja* (`def ... := ...`) stałej o nazwie `ss` jako funkcji, która *ma parametr* czyli
-- *wejście* typu `Nat` (`(n : Nat)`), co znaczy, że *akceptuje i przetwarza argumenty* tego typu, i
-- *zwraca rezultat* typu `Nat` (`: Nat`), czyli ma takie *wyjście*. Ta funkcja w swoim *ciele*
-- (`Nat.succ (Nat.succ n)`) dwukrotnie *stosuje* funkcję `Nat.succ` do *argumentu*, który *na
-- skutek ewaluacji zastosowania* tej funkcji stał się *wartością jej parametru*:
def ss (n : Nat) : Nat := Nat.succ (Nat.succ n)

-- Notacja `(n : Nat) : Nat` to tylko jedna z konwencji. Tą samą funkcję możemy zdefiniować tak
-- (nadając jej inną nazwę <to przykład *przestawialności głównego dwukropka* w definicjach
-- *funkcji*: zamiast `(n : Nat) : Nat` piszemy `: Nat → Nat`>):
def ss' : Nat → Nat := (fun (n : Nat) => Nat.succ (Nat.succ n))
-- Czytamy to: Definiuję `ss'` jako stałą typu `Nat → Nat`, czyli funkcję z `Nat`-ów do `Nat`-ów.
-- Wartością tej stałej jest funkcja (anonimowa), stosująca do *dowolnego* (dlatego to jest
-- *zmienna*) termu `n` typu `Nat` kod `Nat.succ (Nat.succ n)`.

#eval ss 1 -- `3`
#eval ss' 1 -- `3`

-- Gdy *zestawiamy* ze sobą funkcję `ss` i jakiś akceptowalny przez nią *argument*, czyli gdy tylko
-- *zapiszemy takie dwa termy obok siebie*, uzyskujemy *od razu, jeszcze przed obliczeniem wyniku*,
-- term (złożony) typu `Nat`, bo *samo* takie zestawienie (nazywane *aplikacją*) jest już opisem
-- unikalnej liczby naturalnej:
#check ss 1 -- `ss 1 : Nat`

-- Inaczej mówiąc: `ss 1 : Nat`, bo `ss : Nat → Nat` i `1 : Nat`. *Na skutek samej aplikacji*
-- zachodzi pewne *przekształcenie na poziomie typu*.

-- Gdy kursor znajduje się na linii `#eval ...` powyżej, Lean *rozpakowuje definicję* stałej `ss`.
-- Treścią tej definicji jest funkcja *anonimowa*, ...
#check (fun (n : Nat) => Nat.succ (Nat.succ n)) -- `... : Nat → Nat`

-- ... a ponieważ w `ss 1` mamy argument `1`, to uzyskujemy (po rozpakowaniu definicji `ss`) taką
-- oto aplikację o typie `Nat`:
#check (fun (n : Nat) => Nat.succ (Nat.succ n)) 1 -- `... : Nat`

-- Ewaluacja (która w tym wypadku jest nazywana też *redukcją*) tej aplikacji polega po prostu na
-- *podstawianiu* i (ewentualnym) dalszym *redukowaniu aplikacji*, to znaczy na tym, że Lean *odrywa
-- ciało funkcji*, czyli część definicji funkcji występującą po symbolu `=>`, ...

-- `Nat.succ (Nat.succ n)`

-- ... i *podstawia argument we wszystkie miejsca wystąpienia (zmiennego) parametru*:
#check Nat.succ (Nat.succ 1) -- `... : Nat`

-- W ten sam sposób ewaluuje (rozpakowując definicję `Nat.succ`, a potem redukując przez
-- podstawianie i odrzucanie części `fun ... =>`) aplikację `Nat.succ 1`, a gdy już obliczy rezultat
-- (`2`), tak samo ewaluuje `Nat.succ 2`. Ponieważ rezultat tej ostatniej aplikacji (`3`) *nie* jest
-- już aplikacją, ewaluacja się na tym kończy.

-- Dlatego każdą definicję funkcji można rozumieć jak pudełko, które ma jedno lub więcej wejść
-- określonego typu (tutaj `(n : Nat)`), jedno wyjście określonego typu (tutaj `Nat`), a w środku
-- którego to pudełka są "przewody" od wejść do jakiś wewnętrznych pudełek (czyli innych funkcji
-- aplikowanych do parametrów w ciele tej funkcji, tutaj `Nat.succ`), których wyjścia, być może
-- przechodząc przez jakieś wewnętrzne pudełka (tutaj wyjście "pierwszego" pudełka `Nat.succ` jest
-- podłączone do jeszcze jednego pudełka `Nat.succ`), ostatecznie zmierzają do wyjścia definiowanej
-- funkcji.

-- Na przykład, definicję `ss` można (w wymyślonej przeze mnie notacji) "zobrazować" tak,
-- interpretując `:` jako zewnętrzny "interfejs", a `-->` jako "przewody kierunkowe":

-- `Nat : --> Nat.succ --> Nat.succ --> : Nat`

-- Czytamy to: Pobieram `Nat-y`, które przepuszczam przez maszynkę o nazwie `Nat.succ`, wynik
-- przepuszczam znowu przez `Nat.succ`, i ostatecznie zwracam rezultat typu `Nat`. Zastosowana tu
-- "graficzna" notacja "przewodowa" sprawia, że *nazwy parametrów stają się zbędne*, ponieważ de
-- facto *są* zbędne:

-- *Parametry to, istniejące dla naszej wygody, oznaczenia połączeń między funkcjami, z aplikacji
-- których składa się dana funkcja*.

-- Gdyby w Leanie można było robić tylko takie rzeczy, byłby to język programowania funkcyjnego jak
-- każdy inny. Ale można robić w nim również takie rzeczy (co sprawia, że w teorii typów można
-- sformalizować praktycznie całą matematykę):

def uogólniona_identyczność (typ : Type) (parametr : typ) : typ := parametr

-- Tą funkcję dwuargumentową można stosować do argumentów różnego typu, trzeba jej tylko powiedzieć,
-- jakiego:
#eval uogólniona_identyczność Nat 1 -- 1
#eval uogólniona_identyczność String "2" -- "2"

-- Typ funkcji `uogólniona_identyczność` to przykład *typu zależnego* (przez co ta funkcja jest
-- <parametrycznie> *polimorficzna*), bo *to, jakiego typu jest ta funkcja, zależy od argumentu*,
-- który podamy jej na wejściu. Konkretnie, *typ* drugiego *parametru* jest tu *wartością*
-- pierwszego *parametru* (stosuję tu `#check`, żeby można się było przekonać, że kod reprezentujący
-- kolejne kroki ewaluacji jest poprawny):

#check uogólniona_identyczność Nat 1
--> (rozpakowanie definicji stałej `uogólniona_identyczność`):
#check (fun (typ : Type) => (fun (parametr : typ) => parametr)) Nat 1
--> (oderwanie ciała i podstawianie):
#check (fun (parametr : Nat) => parametr) 1
--> (oderwanie ciała i podstawianie):
#check 1
-- To koniec ewaluacji, bo nie ma już żadnych aplikacji do zredukowania.

-- Dzięki temu, że w teorii typów mamy *typy zależne*, rezultaty *tych* (częściowych) aplikacji
-- mają *różne* typy:
#check uogólniona_identyczność Nat    -- `... : Nat → Nat`
#check uogólniona_identyczność String -- `... : String → String`

-- To właśnie dzięki typom zależnym teoria typów to język programowania, w którym zdania (takie jak
-- `¬p`, `p → q`, `p ∧ q`, czy `p ∨ q`, gdzie `p q : Prop`), to typy jak każde inne, a *dowody* to
-- dokładnie *termy typów zdaniowych* (np. `(fun (hp : p) => hp) : p → p`), czyli *programy
-- komputerowe* lub *struktury danych*, które *mają jakieś zdanie jako swój typ*. To dzięki typom
-- zależnym można uprawiać całą matematykę jakby to było zwykłe programowanie.

-- (Nawiasem mówiąc, to są dowody tożsamości funkcji `ss` i `ss'`. Dowiesz się, co się tu dzieje, w
-- następnych skryptach.)
example : ∀ (n : Nat), (ss n) = (ss' n) := by intro n; rfl
example : ss = ss' := by rfl

-- Byłoby wspaniale, gdyby udało Ci się czasami potwórzyć ─ pisząc to, jak je rozumiesz, na kartce
-- całymi zdaniami, przy okazji zapisując jakieś przykłady kodu ─ treść następujących pojęć:
--
-- Term, typ, sprawdzanie typu inaczej typowanie, funkcja, parametr, przestawialność głównego
-- dwukropka w definicjach funkcji, argument, typy zależne, ewaluacja
