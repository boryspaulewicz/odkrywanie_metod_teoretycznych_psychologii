----------------------------------------------------------------------------------------------------
-- TYP `Prop`, ZDANIA JAKO TYPY, DOWODY ZDAŃ JAKO TERMY TYPÓW ZDANIOWYCH, IMPLIKACJA JAKO TYP
-- FUNKCJI

/-
Widok z lotu ptaka: Jak myślisz, czy to przypadek, że najważniejszym rodzajem struktury w matematyce
i programowaniu jest funkcja, najważniejszym spójnikiem w logice jest implikacja, najważniejszym
ogólnym rodzajem relacji między zdarzeniami w naukach empirycznych jest wpływ, najważniejszą taką
relacją w psychologii eksperymentalnej jest — zależna od kontekstu — relacja między bodźcami i
reakcjami, którą nazywamy też sposobem reagowania, a najważniejszą — z perspektywy psychologii —
własnością sposobu reagowania jest celowość, która sprawia, że sposób reagowania jest zachowaniem, i
tak się składa, że funkcje, implikacje, wpływanie czegoś na coś, sposoby reagowania, jak również
"celowanie" oznaczamy często za pomocą ... strzałek?

Przypomnienie o pamiętaniu: Na wszelki wypadek przypominam, że kiedy pojawią się trudności, prawie
na pewno będą wynikały albo z moich błędów i nieznajomości Twojej perspektywy, albo z zawartości
*Twojej pamięci*, albo z jednego i drugiego. To znaczy, pomijając znaczenie moich ograniczeń,
trudności pojawią się głównie dlatego, że nie utrwaliły Ci się jeszcze w głowie wprowadzone
wcześniej (gdzie "wcześniej" może oznaczać nawet *poprzednie zdanie*) pojęcia albo terminy
techniczne.

Sugestia na temat sposobu czytania: Przyda się kartka, coś do pisania i minutnik ustawiony na 30
minut. Najpóźniej po 30 minutach lepiej zrobić co najmniej 5-minutową przerwę. Notatki nie muszą być
ani mądre, ani eleganckie; liczy się przede wszystkim metarefleksja dotycząca tego, co i jak
zanotować, jak również potężny wpływ pisania (albo rysowania!), zwłaszcza ręcznego, na
zapamiętywanie.

W logice, której będziemy się teraz uczyć:

1. Jeżeli `p` i `q` to zdania, to:

2. Ze zdania-implikacji `p → q`, które czytamy jako "jeżeli `p`, to `q`", i zdania `p` *wynika*
   zdanie `q`.

Wynikanie a implikacja: To *wynikanie* to nie to samo, co *implikacja*. Implikacja, to znaczy zdanie
o postaci `p → q`, *wyraża* wynikanie, natomiast wynikanie, o którym mowa w regule 2, dotyczy
możliwości *dopisania* czegoś *w dowodzie*, jako kolejnego elementu w skończonej sekwencji
dopuszczalnych kroków. I temu wynikaniu jest w pewnym sensie bliżej do symbolu derywacji `⊢` niż do
symbolu funkcji / implikacji `→`, rozumianego w tym kontekście jako spójnik zdaniowy,
przekształcający uporządkowane pary zdań (takie jak wcześniej para `p` i `q`) w zdania-implikacje
(takie jak `p → q`). Na przykład, ...

`[p]`, `p`

... to dwa kroki dowodu, z których pierwszy jest tym razem oznaczony jako założenie (`[...]`) i jako
taki nie musi z niczego wynikać. Istnienie tego (być może fragmentu większego) dowodu pozwala w tym
miejscu zamiast *sekwencji* zdań `[p]`, `p` — która *nie* jest logicznym zdaniem tylko stwierdzeniem
w metajęzyku logiki — napisać *jedno* zdanie `p → p`.

Zapowiedź przyszłych objawień: Czy widzisz związek reguły 2, dotyczącej użycia implikacji, z
*aplikacją funkcji* w teorii typów?:

Jeżeli `X : A → B` i `Y : A`, to `X Y : B`.

Kontynuacja:

3. Jeżeli, zakładając zdanie `p`, możemy w jakiś sposób udowodnić zdanie `q`, korzystając lub *nie*
   korzystając w tym dowodzie z założenia `p`, to możemy dopisać jako udowodnione zdanie `p → q` (i
   "zamknąć" założenie `p`, o czym opowiem później).

Terminologia: Regułę 2 — jeżeli w dowodzie mamy już `p → q` i `p`, to możemy dopisać `q` — nazywamy
regułą odrywania, albo modus ponens (łac. "modus" znaczy "sposób", a "ponens" znaczy "twierdzący")
albo modus ponendo ponens, co tłumaczymy na polski jako "sposób potwierdzający potwierdzeniem".

Syntaktyczność: Zwracam uwagę, że to są reguły *syntaktyczne*, ponieważ mówią *tylko* o
dopuszczalnych sposobach i warunkach *dopisywania wyrażeń*. Akurat reguła 2 mówi, co można *dopisać*
do dowodu, w którym wcześniej *zapisaliśmy* (również zgodnie z regułami syntaktycznymi) jakieś
formalne zdania o *postaci ogólnej* (bo `p` i `q` to *zmienne zdaniowe*) `p → q` i `p`.

Oddalenie: *Dedukcją naturalną* nazywamy *rachunek dowodzenia*, będący właśnie zestawem tego rodzaju
reguł syntaktycznych. Nazywamy te reguły dedukcją *naturalną* tylko dlatego, że zdaniem jej dwóch
niezależnych odkrywców, to znaczy Stanisława Jaśkowskiego, który ją odkrył w latach dwudziestych, i
Gerharda Gentzena, który ją odkrył w latach trzydziestych dwudziestego wieku, te reguły miały
odpowiadać w jakiś sposób "naturalnemu" sposobowi rozumowania.

Poniżej podałem reguły dedukcji naturalnej dla pozostałych spójników, to znaczy dla koniunkcji (`∧`
czyli "i", zapisywanej jako `\and`), alternatywy (`∨` czyli "lub", zapisywanej jako `\or`) i negacji
(`¬` czyli "nie", zapisywanej jako `\neg`). Zapisałem je posługując się konwencją, zgodnie z którą
`A`, `B` / `C` czytamy jako: Jeżeli w dowodzie są już gdzieś wcześniej zapisane wyrażenia o postaci
`A` i `B`, to można dopisać wyrażenie o postaci `C`. Kiedy pojawia się elipsa — `A` ... `B` —
czytamy ją jako "z `A` można wyprowadzić `B`".

Dwa rodzaje syntaktycznych reguł dowodzenia: Mamy tu dwa rodzaje reguł, te nazywane regułami
*wprowadzania* i mówiące o tym, kiedy możemy *dopisać* jakieś zdanie do dowodu, i te nazywane
regułami *eliminacji*, mówiące o tym, w jaki sposób zdań o danej strukturze możemy w dowodzie
*użyć*, co tutaj sprowadza się do określenia, co możemy dopisać, jeżeli już wcześniej mamy zapisane
pewne zdanie lub zdania. Na przykład, podana ostatnio regula 2 dotyczy tego, jak możemy użyć
implikacji w dowodzie do udowodnienia jakiegoś zdania, czyli na dopisanie czego pozwala nam
zapisanie jakiejś implikacji, a reguła 3 dotyczy tego, kiedy możemy dopisać implikację.

Nazwy skrótowe: Ponieważ będziemy z nich później korzystać, nadałem tym regułom krótkie nazwy. Na
przykład `kw0` to reguła dla *k*oniunkcji, dotycząca *w*prowadzania, i to jest jedyna taka reguła,
dlatego pojawia się tam indeks `0`, a nie `1` lub `2`.

Sugerowana postawa: Nie przejmuj się, jeżeli na tym etapie niektórych z tych reguł nie rozumiesz
albo wydają Ci się niepokojąco skomplikowane, lub jest ich po prostu za dużo; będziemy jeszcze wiele
razy do nich wracać:

(`kw0`) Wprowadzenie koniunkcji:    `p`, `q` / `p ∧ q`.

(`ke1`) Eliminacja koniunkcji 1:    `p ∧ q` / `p`.

(`ke2`) Eliminacja koniunkcji 2:    `p ∧ q` / `q`.

(`aw1`) Wprowadzenie alternatywy 1: `p` / `p ∨ q`.

(`aw2`) Wprowadzenie alternatywy 2: `q` / `p ∨ q`.

Wstępne objaśnienie: Reguła eliminacji dla alternatywy jest taka skomplikowana dlatego, że
zakładając `p ∨ q` jeszcze nie rozstrzygamy, czy prawdziwe jest zdanie `p`, czy zdanie `q`, czy oba
te zdania. A wobec tego żeby jakieś zdanie (tu oznaczone zmienną `r`) wynikało ze zdania `p ∨ q`,
musi wynikać z *dwóch* możliwości, to znaczy z *samego* zdania (oznaczonego jako) `p` *i* z *samego*
zdania `q`:

(`ae0`) Eliminacja alternatywy:     `p ∨ q`, `p → r`, `q → r` / `r`.

Wstępne objaśnienie: Reguły dla negacji biorą się stąd, że negacja działa jak *implikacja do fałszu*
(o czym coś powiem kiedy indziej), a w tej logice *z fałszu* (i ze sprzeczności) *wynika wszystko*
(o czym też powiem kiedy indziej):

(`nw0`) Wprowadzenie negacji:       `p` ... `q ∧ ¬q` / `¬p`.

Wstępne objaśnienie: Reguła `ne0` mówi, że para sprzecznych założeń pozwala na dopisanie do dowodu
dowolnego zdania (łac. ex contradictione quodlibet).

(`ne0`) Eliminacja negacji:         `p`, `¬p` / `q`.

Dopiszę tu jeszcze w tym samym stylu reguły dla implikacji:

(`iw0`) Wprowadzenie implikacji:    `p` ... `q` / `p → q`.

(`ie0`) Eliminacja implikacji:      `p → q`, `p` / `q`.

Pocieszenie: I to by było w zasadzie na tyle, jeżeli chodzi o dedukcję naturalną, bo równoważność,
którą zapisujemy jako `p ↔ q` (`↔` uzyskasz pisząc `\iff`), to z definicji koniunkcja dwóch
implikacji — `(p → q) ∧ (q → p)`.

Oddalenie: Te dziesięć reguł to również w pewnym sensie cały tak zwany *klasyczny rachunek zdań*,
oznaczany zwykle skrótem "KRZ". W logice traktujemy je *aksjomatycznie*, co znaczy, że nie są to
*założenia*, tylko *wybory* (językowe), wyrażające w postaci mechanicznie stosowalnych reguł pewną —
uniwersalnie użyteczną w matematyce — interpretację spójników zdaniowych. Na przykład, reguły `k**`
odpowiadają pewnemu bardzo ograniczonemu, bo dającemu się wyrazić za pomocą małego zbioru
jednoznacznych formalnych reguł, rozumieniu spójnika "i", gdy ten łączy dwa zdania.

Zadanie 1: Wydaje mi się, że na tym etapie jedyna reguła eliminacji alternatywy (`ae0`) i obie
reguły dla negacji (`nw0` i `ne0`) mogą być dla Ciebie trudniejsze do zrozumienia i zapamiętania,
dlatego proponuję, żebyś spróbowała sobie objaśnić po swojemu przede wszystkim te pozostałe reguły.
Może na przykład odczytaj je na głos, zastępując warunki stosowania (podane przed ukośnikiem) przez
wypowiedź dotyczącą tego, że jakieś zdania zostały już zapisane zgodnie z regułami dowodzenia w
jakimś dowodzie, a opis dopuszczalnego przekształcenia (albo "rozwinięcia") dowodu (podany po
ukośniku) zastępując wypowiedzią dotyczącą dopuszczalności dopisania jakiegoś zdania do (wtedy już
rozważanego albo danego) dowodu. Na typ etapie wystarczy chyba zrobić taką umiarkowanie generatywną
powtórkę tylko raz.

Zapowiedź przyszłych objawień: Czy widzisz pewne podobieństwo albo coś w rodzaju analogii między
regułami dla koniunkcji i alternatywy? A między regułami dla implikacji i negacji?

A oto przebieg konstruowania zgodnego z tymi regułami dowodu *twierdzenia o kontrapozycji*:

Sugerowana postawa: Spróbuj się na początku skupić na samych poszczególnych formalnych
przekształceniach, jakby to była jakaś niezobowiązująca gra (którą zresztą jest). Na tym etapie nie
próbuj za wszelkąc cenę zrozumieć ich sensu, postaraj się zachować pewien spokój, a przede wszystkim
*nie spiesz się* i może rozglądaj się czasem po okolicy (tego tekstu).

Zdanie-cel do udowodnienia to `(p → q) → (¬q → ¬p)`.

Dowody często najłatwiej się robi *od końca*! Dotyczy to zwłaszcza osób początkujących, które — jak
wiemy z badań dotyczących nabywania umiejętności i rozwiązywania problemów — częściej niż "eksperci"
polegają na strategii poszukiwania środków ze względu na (pod)cele.

No więc będziemy ten dowód (re)konstruować od końca, czyli od celu: Najogólniejsza, czyli jakby
końcowa struktura tego zdania to `A → B`, gdzie `A` to implikacja `(p → q)`, a `B` to implikacja do
tamtej przeciwstawna `(¬q → ¬p)`. Żeby udowodnić, czyli wprowadzić do dowodu, jakąkolwiek
implikację, musimy użyć reguły `iw0`, ponieważ nie ma innego sposobu wprowadzenia implikacji:

(`iw0`) `A` ... `B` / `A → B`

To znaczy, że musimy założyć `A`, w tym miejscu równe `p → q`, i w jakiś sposób wyprowadzić, to
znaczy udowodnić za pomocą reguł dedukcji, `B`, w tym miejscu równe `¬q → ¬p`:

`p → q` ... `¬q → ¬p`

I znowu możemy uzupełniać ten zawierający dziurę (...) dowód od końca: Zdanie-cel do udowodnienia to
teraz znowu implikacja, a zatem musimy znaleźć sposób, żeby załatać dziurę w następującej sekwencji
kroków:

`p → q`, `¬q` ... `¬p`

Ten wielokropek przesunąłem, a nie dopisałem nowy, bo załatanie tej ostatniej dziury jest równoważne
załataniu tej poprzedniej (co może Ci się <słusznie> kojarzyć z przestawialnością głównego
dwukropka).

Nasz cel stał się jeszcze prostszy, bo mamy teraz udowodnić zdanie `¬p`, być może korzystając w
jakiś sposób z wcześniejszych założeń `p → q` i `¬q`. I znowu uzupełniamy, czy może raczej
wypełniamy dowód od końca: Patrzymy na listę reguł dedukcji naturalnej i widzimy, że jest tylko
jeden sposób wprowadzenia negacji (`nw0`), który polega na tym, że zakładając negowane zdanie
wyprowadzamy *jakąś* sprzeczność (w regule `nw0` `q` jest lokalną zmienną):

`p → q`, `¬q`, `p` ... `A ∧ ¬A`

Tutaj musimy się domyślić, że jedynym obiecującym kandydatem dla wartości zmiennej `A` jest (również
będące tutaj zmienną) zdanie `q`:

`p → q`, `¬q`, `p` ... `q ∧ ¬q`

Dalej od końca: Nie mamy innego wyjścia, jak użyć reguły `kw0`, co wyraziłem tym razem w wymyślonej
dla potrzeb dydaktycznych notacji -(<nazwa_reguły> <argument_1> <argument_2> ...)->, oznaczającej
przejście polegające na zastosowaniu określonej reguły do określonych argumentów ...

`p → q`, `¬q`, `p` ... `q`, `¬q` -(`kw0` `q` `¬q`)-> `q ∧ ¬q`

... a skoro `¬q` mamy już zapisane *przed* dziurą, to tak naprawdę musimy wypełnić dziurę w tym:

`p → q`, `¬q`, `p` ... `q` -(`kw0` `q` `¬q`)-> `q ∧ ¬q`

To znaczy, że w tym momencie pozostaje nam uzyskać w jakiś sposób `q` z założeń `p → q`, `¬q` i `p`.
Co będzie proste, skoro jest tylko jeden, oczywisty sposób, żeby to zrobić, polegający na
zastosowaniu `ie0` do argumentów-założeń `p → q` i `p`:

`p → q`, `¬q`, `p` -(`ie0` `p → q` `p`)-> `q` -(`kw0` `q` `¬q`)-> `q ∧ ¬q`

Nie ma już żadnej dziury, zostaje więc tylko "sprzątanie", czy raczej "finalizowanie" de facto już
*osiągniętych celów*, w kolejności *od końca*:

Na mocy `nw0` możemy zastąpić ostatni fragment dowodu:

`p` -(`ie0` `p → q` `p`)-> `q` -(`kw0` `q` `¬q`)-> `q ∧ ¬q`

przez `¬p`:

`p → q`, `¬q`, `¬p`

Na mocy `iw0` możemy zastąpić fragment będący teraz ostatnim, to znaczy `¬q`, `¬p`, przez `¬q → ¬p`:

`p → q`, `¬q → ¬p`

Na koniec jeszcze raz stosujemy `iw0` i osiągamy w ten sposób wyjściowy cel: `(p → q) → (¬q → ¬p)`.

QED

Pocieszenie i zapowiedź przyszłych objawień: Jeżeli jeszcze nie masz w tym wprawy, to chociaż
poszczególne kroki tego dowodu mogą Ci się wydawać względnie zrozumiałe i proste, to jednak całość,
podobnie jak proces konstruowania dowodu, może Cię trochę przerastać i możesz mieć wrażenie, że
przechodzisz przez niego z nosem w podłodze, ponieważ brakuje Ci względnie jasnej świadomości
otaczającego kontekstu. To naturalny etap, po którym stopniowo będziesz coraz częściej widziała
coraz bardziej złożone struktury i procesy z coraz większej "mentalnej wysokości".

Oddalenie przez zmniejszenie: Żeby udowodnić implikację, trzeba udowodnić następnik zakładając
poprzednik. Najważniejsze tutaj jest zauważenie, że zdanie `(p → q) → (¬q → ¬p)` to implikacja do
implikacji do implikacji, bo udowodnienie negacji polega na udowodnieniu pewnej implikacji. Trzeba
więc tylko "oderwać" *trzy* założenia — `p → q`, `¬q` i `p` — i uzyskać sprzeczność z `¬q` i z pary
`p → q` i `p`.

Rozdzielność formy i treści: Formalny dowód twierdzenia to jedno, a jego sens to co innego. Co w
takim razie może nam *powiedzieć* to raz na zawsze udowodnione formalne zdanie? Można powiedzieć, że
twierdzenie o kontrapozycji wyraża częściowo konsekwencje implikacji dotyczące *granic spójności*
*zbioru* zdań:

Ze zdania `p → q` wynika, że *nie może* (to jest ta *normatywna graniczność* albo "granicowość") być
*jednocześnie* (a tutaj widać, że chodzi o *zbiór* zdań) tak, że zdanie `p` jest prawdziwe, a zdanie
`q` jest fałszywe.
-/

----------------------------------------------------------------------------------------------------
-- ALTERNATYWNA INTERPRETACJA SYNTAKTYCZNYCH REGUŁ DEDUKCJI W KATEGORIACH ISTNIENIA LUB MOŻLIWOŚCI
-- SKONSTRUOWANIA DOWODÓW

/-
To teraz wróćmy do zapisanych podobnie jak na początku reguł dla implikacji:

1. Jeżeli `p` i `q` to zdania, to jeżeli _mamy_ (jako założenie lub wniosek) zdanie `p` i możemy
   (używając reguł dedukcji) _wyprowadzić_ w danym miejscu dowodu zdanie `q`, to możemy _dopisać_
   zdanie `p → q`.

2. Jeżeli `p` i `q` to zdania, to jeżeli _mamy_ `p → q` i `p`, to możemy _dopisać_ `q`.

Zrobimy teraz coś ze słowami zapisanymi pismem pochyłym: Jeżeli przyjmiemy *interpretację*, zgodnie
z którą "zdanie `p` *jest prawdziwe*" znaczy to samo, co "zdanie `p` *ma dowód*", to *założenie* `p`
w dowodzie będzie równoznaczne z założeniem, że `p` *ma jakiś*, to znaczy bliżej nieokreślony
*dowód*, a *wprowadzenie* zdania `p` do dowodu będzie równoznaczne z *konstrukcją dowodu* (z innych,
być może bliżej nieokreślonych dowodów) zdania `p`.

Na przykład, zdanie `p → p` ma dowód konstruktywny, ponieważ jest nim każdy "mechaniczny" sposób
uzyskiwania dowodów zdania `p` z ... dowodów zdania `p`. Dowodem implikacji `p → p` jest więc
(pewnego rodzaju) *funkcja identycznościowa*, którą niewątpliwie można skonstruować dla każdego
typu, niezależnie od tego, czy ten typ jest zamieszkany, czy nie. W szczególności, żeby istniał
dowód zdania `p → p`, nie muszą istnieć dowody zdania `p`, tak samo jak ogólnie w logice formalna
poprawność (czyli trafność) rozumowania nie wymaga, żeby przesłanki były prawdziwe.

Zmiana objaśnienia reguł, wynikająca ze zmiany interpretacji: Wszystkie reguły wprowadzania i
eliminacji, które wcześniej wyrażaliśmy w kategoriach *występowania* i możliwości *dopisywania*, w
określonych składniowo warunkach, zdań o określonej strukturze, możemy teraz wyrazić w kategoriach
*hipotetycznych dowodów* i możliwości *skonstruowania dowodów* (z dowodów "konkretnych" lub
hipotetycznych / jakichś) określonych zdań. Na przykład, w przypadku implikacji te nowe reguły
możemy teraz wyrazić tak:

1. Jeżeli `p` i `q` to zdania, to jeżeli `p` ma jakiś dowód, i w tym kontekście możemy skonstruować
   dowód `q`, to cała ta konstrukcja jest dowodem `p → q` (niezależnie od tego, czy w konstrukcji
   dowodu `q` korzystamy z dowodu `p`).

2. Jeżeli `p` i `q` to zdania, to jeżeli zdania `p → q` i `p` mają jakieś dowody, to w tym
   kontekście możemy skonstruować dowód zdania `q`, stosując dowód zdania `p → q` do dowodu zdania
   `q`.

Oddalenie: Co się tutaj właściwie dzieje? Korzystamy z interpretacji nazywanej w skrócie "PAT", co
można rozwinąć zarówno do "Propositions As Types", czyli *zdania jako typy*, jak i do "Proofs As
Terms", czyli *dowody jako termy* (typów zdaniowych). To tylko inne określenie na tak zwaną
odpowiedniość Curry'ego-Howarda.

Dowodzenie jako programowanie: Z tej perspektywy dopisanie do dowodu implikacji (reguła 1) to po
prostu konstruowanie funkcji przez abstrahowanie od zmiennej, oznaczającej jakiś term typu
zdaniowego (akurat tutaj typu `p`). To jednocześnie odpowiada przestawieniu głównego dwukropka w
lewo w definicji funkcji albo w przykładzie osądu (`example`) w Leanie.

Wyjaśnienie zagadki "zamknięcia" założenia: A skoro *przesunięcie* głównego dwukropka w lewo polega
dokładnie na tym, że coś, co było po lewej jako specyfikacja zmiennej / parametru, *przechodzi* na
prawo jako nagłówek funkcji, a więc zostaje *usunięte* z lewej (i staje się "interfejsem wejściowym"
termu będącego funkcją), to mamy tu również odpowiednik, skądinąd tajemniczego, "zamykania"
założenia, o którym jest mowa w regule dedukcji naturalnej, dotyczącej wprowadzania implikacji (tym
razem oznaczając założenie nawiasami kwadratowymi):

`[p]`, ... `q` / `p → q`

co odpowiada teoriotypowemu ...

`[..., p : Prop, hp : p] ⊢ ... : q`

`[...] ⊢ (fun (hp : p) => ...) : p → q` (abstrahowanie)

... co odpowiada w Leanie wymienności osądów zapisanych tak: -/

example (p : Prop) (hp : p) : p := hp

example (p : Prop) : p → p := fun (hp : p) => hp -- (abstrahowanie)

/-
A dlaczego abstrahowanie "zabiera", "pochłania" albo "inkorporuje" zmienną z kontekstu? Można to
uzasadnić na przykład unikaniem redundancji.

Dowodzenie jako programowanie: Z kolei używanie w dowodzie implikacji (reguła 2) to z tej
perspektywy nic innego jak aplikacja funkcji, tyle, że w tym wypadku przekształcającej dowody zdań w
dowody (być może innych) zdań.

Oddalenie: Najważniejsza nowość polega na tym, że zdania są typami (i jednocześnie termami typu
`Zdanie` a w Leanie `Prop`) i "pracujemy" z ich (czasami bliżej nieokreślonymi) *dowodami*, a nie z
oderwanymi od kwestii istnienia dowodu założeniami (co nie znaczy, że wszystkie dowody używane w
naszych dowodach są "konkretne"!). Właśnie dlatego powstającą w ten sposób logikę nazywamy
konstruktywną.
-/

-- Dowodzenie jako programowanie: No dobrze, a czy pamiętasz *funkcję identycznościową* na liczbach
-- naturalnych?:

example            : Nat → Nat  := fun (n  : Nat) => n
-- (jeżeli dasz mi jakąś liczbę naturalną, to będę mogła dostarczyć liczbę naturalną)

-- To teraz porównaj ją z zapisanym na dwa sposoby *dowodem tautologii* `p → p` ...

example (p : Prop) :  p  →  p   := fun (hp :  p)  => hp
-- (jeżeli dasz mi jakiś dowód zdania `p`, to będę mogła dostarczyć dowód zdania `p`)

example (p : Prop) (hp : p) : p := hp

-- ... i z tym samym dowodem zapisanym w bardziej tradycyjnym metajęzyku osądów teorii typów:

-- (1) `[p : Prop, hp : p] ⊢ hp : p`

-- (2) `[p : Prop] ⊢ (fun (hp : p) => hp) : p → p`

/-
Objaśnienie i interpretacja zapisu teoriotypowego: W kontekście, czyli w nawiasach kwadratowych,
mamy tu zmienne `p` i `hp`. Zwracam uwagę, że gdybyśmy najpierw nie określili typu zmiennej `p`, typ
zmiennej `hp` byłby nieokreślony. Czy już zauważyłaś, że mamy tu do czynienia z typem zależnym? Bo
przecież *typ* zmiennej `hp` *zależy od wartości*, z konieczności wymienionej wcześniej, zmiennej
`p`.

Wyprowadzenie (2) z (1) to nic innego jak podstawowa (i odwracalna) operacja ("konkretyzacji" albo
eksplikacji albo "inkorporacji") *abstrahowania* (poprzez zrobienie z części kontekstu "interfejsu
wejściowego"), czyli operacja konstruowania (albo "implementacji" albo "wcielania") funkcji.
-/

-- Dowodzenie jako programowanie: To może teraz reguła eliminacji dla implikacji?

example (p : Prop) (q : Prop) (hpq : p → q) (hp : p) : q := hpq hp

-- Co oczywiście jest tylko szczególnym przypadkiem aplikacji jakiejś funkcji do jakiegoś argumentu:

example (a : Type) (b : Type) (hab : a → b) (ha : a) : b := hab ha

/-
Zadanie 2: Udowodnij te dwie wymienione poniżej i w pewnym sensie bardziej eksplicitne, bo
uzyskujemy je przesuwając główny dwukropek w lewo, wersje reguły eliminacji dla implikacji,
zastępując słowo kluczowe `sorry` brakującym fragmentem konstrukcji. Słowo kluczowe `sorry`
odpowiada mniej więcej temu, co wcześniej oznaczałem czasem wielokropkiem, i powoduje, że Lean nie
zgłasza błędu, gdy w danej konstrukcji czegoś w tym miejscu brakuje. Będziesz wiedziała, że dowód
jest poprawny, kiedy Lean będzie "czuwał" w oknie po prawej i nie będzie ani słów `sorry`, ani
komunikatów o błędzie.

Podpowiedź: Trzeba tu skonstruować funkcję — bo typ rezultatu ma strzałkę — która będzie
przekształcała termy typu `p`, czyli w tym kontekście (`(p q : Prop)`) dowody zdania `p`, w dowody
zdania `q`. Zacząłem już konstruować tą funkcję, a Tobie zostało do zrobienia jej (niewielkie)
ciało, w którym trzeba w jakiś sposób uzyskać term typu `q`, mając do dyspozycji jakieś termy typu
`p → q` i `p`.

(gdy parametry wymienione obok siebie mają ten sam typ <a tutaj występujące obok siebie zmienne `p`
i `q` mają typ `Prop`>, można je zapisywać w takim wygodnym skrócie <tutaj `(p q : Prop)`>)
-/

example (p q : Prop) (hpq : p → q) : p → q := fun (hp : p) => sorry

example (p q : Prop) : (p → q) → (p → q) := fun (hpq : p → q) => fun (hp : p) => sorry

-- Powtórka: Na wszelki wypadek przypominam, że to jest w zasadzie ten sam przykład / osąd, tylko
-- inaczej zapisany, ponieważ przestawianie głównego dwukropka (a w teoriotypowych osądach symbolu
-- derywacji `⊢`) w lewo, czyli abstrahowanie, jest odwracalne.

-- Można to było zrobić również tak, ale ta wersja nie jest chyba zbyt pouczająca:

example (p q : Prop) : (p → q) → (p → q) := fun (hpq : p → q) => hpq

-- Można też całkiem opróźnić kontekst, to znaczy abstrahować od wszystkiego, tak:

example : (p : Prop) → ((q : Prop) → ((p → q) → (p → q))) :=
  fun (p : Prop) => (fun (q : Prop) => (fun (hpq : p → q) => hpq))

/-
Zadanie 3: Udowodnij zdanie `p → (q → p)`, używając do tego `example` i korzystając z
dotychczasowych przykładów jako źródeł wskazówek. Zobaczysz wtedy jeden parametr podświetlony na
szaro, i to nie będzie komunikat o błędzie, tylko to będzie *ostrzeżenie o stylu*. W tym ostrzeżeniu
będzie chodziło o to, że w dowodzie tego zdania co prawda pojawia się jako parametr bliżej
nieokreślony dowód zdania `q`, ale z dowodu `q` w dowodzie zdania `p → (q → p)` nie korzystamy.

Podpowiedź: Żeby to zdanie było ... zdaniem, trzeba w jakiś sposób zdecydować, na przykład zapisując
to w kontekście / przed głównym dwukropkiem, że symbole `p` i `q` mają oznaczać jakieś zdania. A
term typu `A → (B → C)`, gdzie `A`, `B` i `C` to jakiekolwiek typy, jest funkcją, która zwraca
funkcję.
-/

----------------------------------------------------------------------------------------------------
-- DOSKONALE CZYSTE LUSTRO TAUTOLOGII IDENTYCZNOŚCIOWEJ

/-
O mechanice teorii typów: Reguła *wprowadzania zmiennej* w teorii typów mówi, że jeśli jakiś term
jest ze względu na dany kontekst typem, to można do tego samego kontekstu dopisać unikalną nazwę
zmiennej tego typu:

(Wprowadzanie zmiennej) Jeżeli ...

- `Γ` jest (poprawnym, bo z definicji inne nie istnieją) kontekstem

- `A : Type`

- i symbol `typ` nie pojawia się w `Γ`,

... można dopisać osąd  `Γ, typ : A ⊢ typ : A`.

gdzie `Γ, typ : A` oznacza kontekst, który powstaje z `Γ` przez dopisanie na koniec deklaracji
zmiennej `typ : A`.

Wyprowadzenie uogólnionej identyczności w "czystej" wersji teorii typów: Ponieważ reguła
wprowadzania zmiennej działa dla każdego kontekstu, to dla pustego (`Γ` = `[]`) też, a zatem:

(1) `[typ : Type] ⊢ typ : Type` (wprowadzenie zmiennej, bo `typ` to nowa nazwa, a `Type` jest typem)

(2) `[typ : Type, x : typ] ⊢ x : typ`                         (j.w., bo według (1) `typ` jest typem)

(3) `[typ : Type] ⊢ (fun (x : typ) => x) : typ → typ`                            (abstrahowanie (2))

(4) `[] ⊢ (fun (typ : Type) => (fun (x : typ) => x)) : (typ : Type) → typ → typ` (abstrahowanie (3))

W ten sposób w "czystej" (wersji) teorii typów możemy wyprowadzić konstrukcję znanej Ci już
uogólnionej identyczności.

Znaczenie syntaktycznych reguł wyprowadzania osądów w teorii typów: Reguły, które w tej teorii
stosujemy, gwarantują, że nie ma żadnych "niejasności", ponieważ każdy symbol ma określony typ, a
każda konstrukcja "istnieje" w tym znaczeniu, że odpowiada pewnej efektywnej procedurze
obliczeniowej, czyli wykonywalnemu algorytmowi, czyli pewnemu (wyidealizowanemu) deterministycznemu
procesowi fizycznemu.

Logika w Leanie: W Leanie aksjomatycznie `Prop : Type`, a wobec tego, pisząc pod tym względem "po
Leanowemu" ale poza tym w "czystej" teorii typów:

(1) `[p : Prop] ⊢ p : Prop`             (wprowadzenie zmiennej, bo `Prop` jest aksjomatycznym typem)

W Leanie jest też tak, że *termy typu `Prop`*, które interpretujemy jako zdania, *są* same *typami*.
A to oznacza, że możemy dopisać do kontekstu w (1) nową zmienną `hp` o typie `p`:

(2) `[p : Prop, hp : p] ⊢ hp : p`      (wprowadzenie zmiennej, bo (1) gwarantuje, że `p` jest typem)

(3) `[p : Prop] ⊢ (fun hp : p => hp) : p → p`                                    (abstrahowanie (2))

Objaśnienie "twierdzeniowości": Możemy już teraz powiedzieć, że (3) jest przykładem *twierdzenia*,
dokładnie dlatego, że jest (poprawnym, bo inne nie istnieją) osądem, w którym:

1. *stwierdzenie właściwe* (po polsku tak to się nazywa) `(fun hp : p => hp)` jest dowodem pewnego
   *zdania*, ponieważ jest termem typu zdaniowego `p → p` ...

2. i *kontekst nie zawiera hipotez*, to znaczy nie ma w nim zmiennych typów zdaniowych, czyli
   hipotetycznych albo możliwych albo bliżej nieokreślonych czyli jakiś dowodów.

Warunek 1 dotyczy tego, że twierdzenia są zawsze zdaniami, a warunek 2 dotyczy tego, że
zdania-twierdzenia są prawdziwe / stosowalne uniwersalnie. Jedyne, co musiało na tym etapie
konstrukcji zostać w kontekście w kroku (3), to określenie roli nowego, bo przez nas wprowadzonego
symbolu `p`; inaczej wyrażenie `p → p` byłoby tylko ciągiem znaków o nieokreślonym znaczeniu.

Przestawialność głównego dwukropka / parametryczność w twierdzeniach: Ale od tego też możemy
abstrahować, nie zmieniając sensu czy funkcjonalności tego twierdzenia, tylko sprawiając, że trochę
*inaczej się go używa*. Gdybyśmy chcieli zastosować, czyli aplikować, to (anonimowe) twierdzenie,
czyli pewną funkcję, to jako pierwszy argument musielibyśmy podać jakieś zdanie:

(4) `[] ⊢ (fun (p : Prop) => (fun (hp : p) => hp)) : (p : Prop) → p → p`

Dla porównania, funkcja skonstruowana w (3) jest aplikowalna tylko tam, gdzie `p` to jakiś typ, i
jest twierdzeniem tylko tam, gdzie `p : Prop`.

Pełna vs. niepełna formalność: Dla porównania, tradycyjny dowód skonstruowany za pomocą reguł
dedukcji naturalnej musi się składać z wyrażeń w języku formalnym i w języku naturalnym, co widać
wyraźnie tu:

Jeżeli `p` to zdanie, to jeżeli założymy `p`, to spełniamy warunek `p` ... `q` w `iw0`, przyjmując,
że `q` oznacza również `p`, a "dziura" jest pusta. A wobec tego `p → p`.

Zalety pełnej formalizacji: Konstrukcja (4) zawiera, jako swoją część, udowodownione (parametryczne)
zdanie, jak również dowód tego zdania. W dodatku struktura tego *jednego* dowodu / stwierdzenia
właściwego pozwala zrekonstruować *wszystkie* etapy jego konstrukcji. Pojedynczy i w pewnym sensie
samowystarczalny osąd (4) to zatem *jednocześnie* pewne jednoznacznie zapisane zdanie i jego pełny
dowód!

Lean automatycznie sprawdza wyprowadzalność teoriotypową: Jak wiesz, osąd (3) możemy w języku Lean
zapisać  tak ...
-/

example (p : Prop) : p → p := (fun (hp : p) => hp)

/-
... i nie musimy przejmować się jego wyprowadzaniem, bo Lean automatycznie sprawdza poprawność
składniową (a aprobatę wyraża milcząc).

Istnieje nieskończenie wiele sposobów udowodnienia tego samego zdania w kodzie: To teraz jeszcze raz
przypomnę Ci uogólnioną identyczność, która w postaci jeszcze bardziej uogólnionej niż (4) nazywa
się w Leanie `id` (nie przejmuj się tym `Sort`-em i nawiasami klamrowymi; chodzi tu o możliwość
automatycznego obsłużenia typów dowolnego *rzędu* <inaczej sortu>):
-/

#check id -- `id.{u} {α : Sort u} (a : α) : α`

-- Co powiesz na to?:

example (p : Prop) : p → p := id

/-
Objaśnienie i interpretacja: Ten ekstremalnie krótki dowód (`id`) działa, ponieważ dowód tego
twierdzenia jest tak naprawdę identycznością, tyle, że "przepuszczającą przez siebie" (jak doskonała
próżnia) albo "odbijającą bez zniekształcania" (jak idealne lustro) wyłącznie termy typu `p`.

Alternatywna notacja: Zanim przejdziemy do podsumowania, może jeszcze wspomnę o tym, że matematycy
nazywają funkcje anonimowe λ-abstrakcjami, i piszą je zwykle mniej więcej tak:

(4*) `[] ⊢ λ p : Prop . (λ hp : p . hp) : (p : Prop) → p → p`
-/

-- W Leanie możemy też tak pisać, zastępując słowo kluczowe `fun` symbolem `λ` (który uzyskasz
-- pisząc `\la` <używam tu nawiasów wokół specyfikacji parametrów niekonsekwentnie, żeby zilustrować
-- fakt, że są opcjonalne>):

example : (p : Prop) → p → p := λ (p : Prop) => (λ hp : p => hp)

----------------------------------------------------------------------------------------------------
-- PODSUMOWANIE: LOGIKA KONSTRUKTYWNA JEST JAK LOGIKA KLASYCZNA, ALE PRAWDZIWE ZNACZY W NIEJ
-- UDOWODNIONE I NIE UPIERAMY SIĘ PRZY ZASADZIE WYŁĄCZONEGO ŚRODKA ALBO ZASADZIE PODWÓJNEJ NEGACJI

/-
W logice konstruktywnej, inaczej intuicjonistycznej, której się teraz uczymy, zdanie prawdziwe
znaczy to samo, co zdanie mające (jakiś) dowód. W logice *klasycznej* ta interpretacja jest zbyt
mocna, ponieważ logika klasyczna zakłada "luźniejsze" pojęcie prawdy. Wszystko, co można udowodnić w
logice konstruktywnej, można też udowodnić w logice klasycznej, ale nie odwrotnie, ponieważ w logice
klasycznej obowiązuje uniwersalnie *zasada wyłączonego środka*, ...

Dla każdego zdania `z`, `z` lub nie `z`.

... równoważna *zasadzie podwójnej negacji*, ...

Dla każdego zdania `z`, jeżeli nieprawda, że nieprawda, że `z`, to `z`.

... która *nie* obowiązuje (uniwersalnie) w logice konstruktywnej, bo też nie każde matematyczne
zdanie prawdziwe da się w matematyce udowodnić (sic!). Ale o tym może kiedy indziej. Dlatego logika
konstruktywna jest *słabsza* (czyli mniej "arogancka").

Jeżeli tylko chcemy, możemy skorzystać z aksjomatu wyłączonego środka, wprowadzając go na przykład
jako (parametryczny) aksjomat (o aksjomatach powiem więcej później, na razie powiem tylko krótko, że
aksjomaty to dokładnie *definicje pozbawione ciała* <!>):
-/

axiom em (z : Prop) : z ∨ ¬z -- `em` to skrót od angielskiego "excluded middle"

/-
Ostrzeżenie: Dowody, które omawiam poniżej, to tylko ilustracje; na tym etapie nie oczekuję, że
zrozumiesz którykolwiek z nich!

To przykładowe twierdzenie, które wymaga skorzystania z zasady wyłączonego środka. Jeżeli nie
uczyłaś się wcześniej logiki, ten dowód może być dla Ciebie jeszcze w tym momencie zbyt
zaawansowany. Używam tu *trybu interaktywnego* (`by`) i tak zwanych (działających tylko w trybie
interaktywnym) *taktyk* `intro`, `apply` i `exact`, które nie są elementami języka teorii typów i o
których opowiem Ci kiedy indziej. Na razie wyjaśnię tylko, że wyrażenie `apply Or.elim (em p)` mówi
Leanowi, że chcemy skonstruować aktualny typ-cel używając (stąd `Or.elim` jak w "Or.elimintation")
aksjomatu wyłączonego środka dla zdania `p` (`em p : p ∨ ¬p`, co jest dowodem alternatywy, stąd "Or"
w `Or.elim`). Funkcje `Or.inl` i `Or.inr` są dostępnymi w Leanie konstruktorami dowodów alternatyw,
wymagającymi dowodów odpowiednio lewego i prawego członu danej alternatywy.
-/

example (p q : Prop) : (¬p → q) → (p ∨ q) := by
   -- Mamy wypełnić dziurę w osądzie `[p : Prop, q : Prop] ⊢ ... : (¬p → q) → (p ∨ q)`.
   intro h
   -- Tu `intro h` = załóżmy `h : ¬p → q` = wypełnię `(fun h : ¬p → q => ...) : (¬p → q) → (p ∨ q)`.
   apply Or.elim (em p)
   -- Co odpowiada zamiarowi wypełnienia dziur w: <założenia> -(`ae0` `p ∨ ¬p` ... ...)-> `p ∨ q`.
   -- Żeby zastosować (`apply`) dowód alternatywy `em p : p ∨ ¬p` do udowodnienia `p ∨ q`, trzeba (w
   -- tym kontekście) wykazać *dwie* rzeczy: 1) że `p ∨ q` wynika z `p`, co jest trywialne, jak i 2)
   -- z `¬p`, co jest może nieco mniej trywialne, ale łatwo zauważyć, że `¬p` i `¬p → q` pozwalają
   -- uzyskać `q`.
   intro hp
   -- Najpierw dostarczamy argument typu `p → (p ∨ q)`, rozpoczynając tworzenie `fun hp : p => ...`
   -- (= tutejsze `intro hp`).
   exact Or.inl hp           -- `exact` ... czytamy jako: ten cel można skonstruować dokładnie tak.
   -- Zrobiliśmy właśnie term typu `p → (p ∨ q)`; zostało nam zrobienie termu typu `¬p → (p ∨ q)`.
   intro np     -- = `(fun np : ¬p => ...) : ¬p → p ∨ q`
   apply Or.inr -- ~ <założenia> -(`aw2` ...)-> `p ∨ q`
   -- Celem jest w tym momencie `q`, bo żeby udowodnić `p ∨ q` stosując (`apply`) `Or.inr`, trzeba
   -- dostarczyć dowód `q`. W ten sposób Lean zmienia cel zależnie od tego, co już zrobiliśmy albo
   -- jakich narzędzi, wymagających jakich argumentów, zamierzamy użyć. Kontekst to w tym miejscu
   -- dowodu `[p : Prop, q : Prop, h : ¬p → q, np : ¬p]`.
   exact h np -- Co daje w tym momencie `q`. QED.

/-
A to jest ten sam dowód zrobiony bez korzystania z trybu interaktywnego. To tylko ilustracje; na tym
etapie nie oczekuję, że zrozumiesz którykolwiek z tych dowodów!
-/

example (p q : Prop) : (¬p → q) → (p ∨ q) :=
   (fun h => Or.elim (em p)
      (fun hp => Or.inl hp)      -- `p` -(`aw1` `p`)-> `p ∨ q`
      (fun np => Or.inr (h np))) -- `¬p` -(`aw2` -(`ie0` `¬p → q` `¬p`)-> `q`)-> `p ∨ q`

/-
A to jest ten sam dowód, zrobiony (od końca) używając reguł dedukcji naturalnej:

Cel to implikacja, ...

`(¬p → q) → (p ∨ q)`

... którą można udowodnić tylko za pomocą `iw0`:

`¬p → q` ... `p ∨ q`

Domyśliwszy się, że inaczej się nie uda, korzystamy z zasady wyłączonego środka, żeby dopisać
założenie `p ∨ ¬p`:

`¬p → q`, `p ∨ ¬p` ... `p ∨ q`

Żeby użyć `p ∨ ¬p`, musimy skorzystać z `ae0`, a to wymaga wykazania, że (w kontekście `¬p → q`)
zdanie `p ∨ q` wynika z każdego z dwóch możliwych powodów prawdziwości tej alternatywy, to znaczy z
samego `p` i z samego `¬p`.

Zdanie `p → (p ∨ q)` to implikacja, którą udowadniamy zakładając `p` i stosując `aw1`.

Zdanie `¬p → (p ∨ q)` to też implikacja, którą udowadniamy zakładając `¬p`, stosując `ie0` do
założeń `¬p → q` i `¬p`, co daje `q`, i uzyskując `p ∨ q` za pomocą `aw2` ze względu na uzyskane
własnie `q`.

W kontekście założenia `¬p → q` zdanie `p ∨ q` wynika zarówno z `p` jak i z `¬p`, a zatem wynika z
założenia `¬p → q` (i z obowiązującego w logice klasycznej aksjomatycznie zdania `p ∨ ¬p`).

Ten dowód, który zrobiliśmy już na trzy sposoby, wymaga zasady wyłączonego środka, ponieważ
poprzednik `¬p → q` rozstrzyga tylko o *zależności* między (hipotetycznymi) dowodami (tutaj zdań
`¬p` i `q`), a wniosek można udowodnić tylko albo podając jakiś dowód `p`, albo podając jakiś dowód
`q`. Aksjomat `em` zastosowany do `p` — `p ∨ ¬p` - pozwala udowodnić następnik, ponieważ w
kontekście `¬p → q` ten następnik wynika w jakiś sposób z każdego z członów `p ∨ ¬p` z osobna.

Powtórne powtórki: Termy typu `Prop` to w naszej teorii typy (niemal) jak każde inne. A więc nie
tylko `Prop` to term *oznaczający* typ (tutaj akurat typ zdań), ale również *termy typu* `Prop` to
*typy*. A co jest termem typu zdaniowego `p`? Jest nim każdy *dowód* `p`.

To nie musi mieć dla Ciebie jeszcze żadnego "uchwytnego" sensu, ale to coś, co trzeba chwilowo
*zaakceptować jako konwencję* (albo interpretację, albo perspektywę, albo punkt widzenia). Po prostu
tak się *umawiamy*, żeby zobaczyć, co z tego wyniknie.

Wobec tego, jeżeli `p : Prop`, to w teorii typów jest *jednocześnie* prawdą, że:

`p → p` to typ funkcyjny, czyli typ funkcji, które w jakiś sposób przekształcają termy typu `p` w
termy typu `p`.

`p → p` to typ funkcyjny, czyli typ funkcji, które w jakiś sposób przekształcają dowody zdania `p` w
dowody zdania `p`.

`p → p` to typ zdaniowy, którego termy są dowodami zdania `p → p`.

`p → p` to implikacja, która "mówi", że ze zdania `p` wynika zdanie `p`.

Jeżeli `p` i `q` to (w danym kontekście) zdania, to jeśli w *jakikolwiek* sposób skonstruujemy term
typu `p → q`, czyli *tak działającą funkcję*, to *udowodnimy* (konstruktywnie) *zdanie* `p → q`, po
prostu dlatego, że to będzie oznaczało, że z każdego dowodu zdania `p` można (w danym kontekście)
zrobić dowód zdania `q`, a zatem zawsze mając jakikolwiek dowód zdania `p`, możemy uzyskać jakiś
dowód zdania `q`.

Pytanie, czy zdanie `p → p` jest twierdzeniem logiki, możemy teraz rozumieć jako pytanie, czy
istnieje term typu `p → p`, czyli czy istnieje (jakakolwiek) funkcja z typu `p` do typu `p`. Żeby
*skonstruować* taką *funkcję*, nie musimy dysponować żadnym konkretnym termem typu `p`, czyli
dowodem zdania `p`. Podobnie, żeby *skonstruować funkcję* z `Nat` do `Nat`, co nie wymagało jeszcze
ani jej stosowania, ani liczenia jakiegoś wyniku, nie korzystaliśmy z żadnej konkretnej liczby
naturalnej.

Żeby upewnić się, czy nasza funkcja "działa", czyli, czy jest faktycznie dowodem zdania `p → p`, nie
musimy jej do niczego stosować — musimy tylko sprawdzić jej typ. A to jest w teorii typów problem
rozstrzygalny (przez algorytm <którego używa między innymi Lean>).
-/
