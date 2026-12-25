-- Tak w Leanie zapisujemy komentarze, które zajmują jedną linię.

/-
  A tak zapisujemy komentarze, które mogą zajmować więcej niż jedną linię. Komentarze są przez Leana
  ignorowane.
-/

----------------------------------------------------------------------------------------------------
-- TERMY, TYPY, OSĄDY, ZMIENNE, KONTEKSTY, FUNKCJE, PARAMETRY, APLIKACJE, ARGUMENTY, SPRAWDZANIE
-- TYPU, REDUKCJA APLIKACJI, ROZWIJANIE DEFINICJI I DEFINIOWANIE

/-
Czemu tak: Zanim zaczniemy się domyślać, o co właściwie chodzi tworzącym publikacje "naukowe"
*psychologom*, nauczymy się czytać ze zrozumieniem *ogólnej struktury* w zasadzie *dowolne* teksty
pisane przez *matematyków*, ponieważ matematycy piszą zwykle znacznie jaśniej i w ich tekstach widać
znacznie lepiej strukturę rozumowań, która zresztą jest prawie zasze bardziej złożona niż ta, którą
możemy znaleźć w typowych publikacjach psychologicznych. Dlatego łatwiej jest ustalić, *o czym*
matematycy mówią, nawet jeżeli często trudno jest zrozumieć *co*. I tak, kiedy na przykład matematyk
pisze coś takiego ...

Fragment prozy matematycznej: "Niech `x` będzie liczbą rzeczywistą. Wtedy _kwadratem_ `x` nazywamy
liczbę rzeczywistą równą wynikowi mnożenia liczby `x` przez samą siebie."

... to taki fragment można rozumieć jako wypowiedź na temat *sensu* albo *znaczenia* pewnych
wyrażeń, czy nawet na temat "natury" pewnych (tutaj akurat matematycznych) obiektów, ale nie trzeba.
Można tego rodzaju tekst również rozumieć w zasadzie najpłycej, jak tylko się da, to znaczy
*syntaktycznie*, jako wypowiedź na temat *dopuszczalności* i *klasyfikacji* (do różnych typów)
pewnych wyrażeń, być może ze względu na inne, wcześniejsze wyrażenia. Sedno tego sposobu czytania
prozy matematycznej można zilustrować tak:

Syntaktyczna interpretacja fragmentu prozy matematycznej: Jeżeli padnie zdanie "Niech `x` będzie
jakąś liczbą", to w kontekście tego zdania można użyć wyrażenia "`kwadrat x`", które będzie wtedy
oznaczało liczbę, co znaczy, że będzie można je w tym kontekście zapisywać wszędzie tam, gdzie może
się pojawić jakaś liczba. Poza tym to wyrażenie zawsze można zamienić na wyrażenie "`x * x`"".

Alternatywne objaśnienie tej samej interpretacji: Inaczej mówiąc, jeżeli `x` jest *zmienną typu
liczbowego*, to możemy *zdecydować* (bo to jest wybór językowy), że słowo `kwadrat` będzie
*oznaczało* (a więc mamy tu do czynienia z definicją) funkcję, którą można stosować do takich
`x`-ów, a której sposób działania (albo używania <jest jakaś różnica?>) jest dany przez wyrażenie `x
* x`.

Stosunkowo naturalna formalizacja: Stąd dzieli nas tylko krok od takiej pełnej formalizacji tej
wypowiedzi, w której wydaje się pojawiać możliwie mała ilość specjalnych symboli, które zresztą i
tak musimy przecież wprowadzić, żeby odróżnić jednoznacznie role poszczególnych fragmentów
wypowiedzi nieformalnej:

`[x : Liczba] ⊢ kwadrat x := x * x : Liczba`

Wydaje mi się, że po tym wprowadzeniu jesteś niemal w stanie domyślić się sama, co oznaczają te
wszystkie "robaczki", takie jak `[`, `]`, `:`, `⊢` i `:=`. To wyrażenie możemy odczytać po ludzku
tak:

Objaśnienie struktury i znaczenia osądu: W kontekście, w którym `x` jest zmienną typu liczbowego —
`[x : Liczba]` (kontektst to tutaj lista oddzielonych przecinkami zmiennych o unikalnych nazwach i
jednoznacznie określonych typach) — można wyprowadzić / skonstruować zgodnie z regułami składniowymi
języka teorii typów (`⊢`) definicję, zgodnie z którą term `kwadrat x` ma oznaczać (`:=`) liczbę daną
przez `x * x` (`x * x : Liczba`).

To przykład formalizacji za pomocą częściowo przeze mnie wymyślonej wersji teorii typów. Jedyne
"zmyślenie" to tutaj konwencja zapisywania definicji, która jest wzorowana na podobnej konwencji
zaproponowanej w moim ulubionym podręczniku do teorii typów, jakim jest "Type Theory and Formal
Proof", przez Geuverta i Nederpelta. A teraz co prawda już nie będę więcej zmyślał (chociaż jeszcze
przytoczę to jedno zmyślenie), za to ze względu na pewne cele będę czasami różne rzeczy tak lub
inaczej *interpretował*.

Spróbuj zachować spokój i nie tracić głowy (czyli kontekstu).

Bardziej od początku: Będziemy najpierw mówić przede wszystkim o tym, że:

`X : Y`

czytamy jako *zdanie*, nazywane *osądem* (o typowaniu): "term `X` ma typ `Y`". Ale czytamy to w ten
sposób tylko jeżeli `X` i `Y` są jakimiś, być może złożonymi, *termami* języka teorii typów. W
szczególności wyrażeń takich jak `tere fere : kuku` raczej nie będziemy nazywać osądami (droczenie
się: chyba, że chodziłoby nam na przykład o ...

`[typ : Type] ⊢ kuku typ := typ : Type`

`[A : Type, B : Type, tere : A → B, fere : A] ⊢ tere fere : kuku B`

... ale nie przejmuj się tym teraz <ani później>).

Najważniejsza konstrukcja w teorii typów: Ponadto, jeżeli `X : A → B`, co czytamy jako "term `X`
jest funkcją (bo w typie jest strzałka) przekształcającą (w jakikolwiek sposób) termy typu `A` w
termy typu `B`", i `Y : A` (odczytaj proszę sama to zdanie), to `X Y : B`.

To znaczy, że w takiej sytuacji, a mówiąc technicznie w takim *kontekście* (czyli `[...] ⊢ <tu>`),
*zapisanie obok siebie*, *bez obliczania żadnego wyniku*, termu (będącego z pewnością funkcją, bo ma
w typie strzałkę) typu `A → B` i termu typu `A`, które to zapisanie obok siebie nazywamy wtedy
*aplikacją* (funkcji do *argumentu* <tej aplikacji>), *jest* termem typu `B`. Podobnie jak sam zapis
(również będący zapisaniem obok siebie operacji i jej argumentów) `2 + 2`, jeszcze zanim obliczymy
wynik, *oznacza* już liczbę, czyli nią de facto w pewnym (funkcjonalnym!) sensie *jest*.

Aplikacja z daleka i z bliska: A zatem już samemu *zapisaniu* obok siebie funkcji i argumentu
akceptowanego przez nią typu towarzyszy pewne *automatyczne* albo "zachodzące z konieczności"
(chociaż tylko w naszych równomyślnych głowach) *przekształcenie na poziomie typów* (tutaj z pary
typów `A → B` i `A` "powstaje" typ `B`). Tego procesu w matematyce opowiadanej półformalnie, nie
mówiąc już o psychologii, zwykle nie widać, bo tam typowanie jest najczęściej niejawne albo rozsiane
po jakimś dłuższym tekście, a u nas cała matematyka teoretyczna, łącznie z każdą logiką, będzie
wyrażona właśnie na poziomie typów. W dodatku strzałka będzie u nas dwuznaczna, bo chociaż zawsze
będzie oznaczała typ funkcji, to czasem będzie też *jednocześnie* oznaczała logiczną implikację. Co
znaczy, że implikacje będą *funkcjami*, a ponieważ matematyka będzie programowaniem, w niemałym
stopniu zatrą się różnice między logikami, matematyką i programowaniem, i wszystkich tych trzech
rzeczy będziemy mogli się uczyć równolegle.

Pocieszenie: Podałem to w ogromnym i na początku pewnie niezrozumiałym skrócie, a teraz zaczniemy na
to potrzeć — czy może raczej do tego podchodzić — powtarzając się przy tym, nierzadko meandrując, i
robiąc to w dodatku z kilku różnych stron.

Wiersz na zachętę: A to jest wiersz, który ułożyłem specjalnie dla Ciebie na zachętę, zatytułowany
"Zaleca się sporządzanie odręcznych notatek":

_Zaleca się sporządzanie odręcznych notatek_

I powtarzanie bez patrzenia i przerabianie tych notatek,

pozbywszy się wcześniej złudnej nadziei,

że odkrywanie w ten sposób swojego (nie)rozumienia

może mieć jakiś prawdziwy koniec

inny niż, ewentualnie, śmierć.

(Borysław Paulewicz, Kraków, 2026)

O powtarzaniu: Żeby Ci tylko nie przyszło do głowy, że w powtarzaniu chodzi o *przekonanie się, że
coś umiesz*, bo wtedy będziesz tego *unikać* i *niczego* szczególnie wartościowego się nie nauczysz!
W notowaniu i samodzielnym powtarzaniu chodzi przede wszystkim o *odkrywanie*, czego się dobrze
*nie* rozumie. Bo:

*Zawsze we wszystkim jest coś, czego się jeszcze nie rozumie*.

Charakteru czy stopnia *nie*rozumienia czegoś *nie da się zobaczyć*, jeśli się nie podejmuje prób
*mówienia o tym* (a jeszcze lepiej pisania <najlepiej całymi zdaniami>).

(Nawiasem mówiąc, niedawano trafiłem na ten urokliwy i pożyteczny klip, dotyczący znaczenia
zapamiętywania w erze internetu: https://youtu.be/mOIO_pmKdmU?si=H7qTIBk4R3GECXey.)

No to zaczynamy (tak, wiem, że pisze się "tę kartkę" <i coś do pisania ⟦w sensie, żebyś może już
miała⟧>, a raczej "jest napisane się").

Początek interaktywnej nauki podstaw teorii typów i Leana: Gdy kursor znajduje się na linii jakiegoś
kodu, a Lean został poprawnie zainstalowany i zintegrowany z edytorem Visual Studio Code, w panelu
po prawej będą się pojawiały różne komunikaty. Na przykład, kiedy umieścisz kursor na linii poniżej,
...
-/

#eval 665 + 2

-- ... zobaczysz po prawej liczbę `667`. *Komenda* (nie term) `#eval` mówi Leanowi, żeby coś "poddał
-- ewaluacji", co akurat tutaj polega na obliczeniu wyniku dodawania.

-- Możemy też zapytać Leana, jaki typ ma term `2`, posługując się komendą `#check`:

#check 2

/-
Teoria typów ⊆ Lean: Lean jest językiem *zawierającym w sobie* język *teorii typów* (zależnych). A
mówiąc dokładniej, asystent dowodzenia Lean jest narzędziem służącym do posługiwania się teorią
typów. Będziemy przede wszystkim pisać w języku teorii typów tak zwane *termy*. Term to każde
*poprawne składniowo* = *typowalne* wyrażenie w języku teorii typów. Każdy term ma unikalny *typ* i,
co ciekawe, z punktu widzenia matematyki teoretycznej w pewnym sensie najważniejsze rzeczy dzieją
się w tej teorii właśnie na poziomie typów. (*Unikalny* znaczy w matematyce *dokładnie jeden*
<danego rodzaju>).

Zadanie 0: Byłoby dobrze, gdybyś już teraz spróbowała choć raz powtórzyć to, co napisałem w tym
ostatnim akapicie, nie zaglądając do niego. Przykłady termów i typów i wyjaśnienia, jak to wszystko
razem działa, będą się pojawiały stopniowo, ale na sporadyczne oswajanie się z terminami
technicznymi nigdy nie jest za wcześnie!

Komendy to nie termy: Symbole `#eval` i `#check` są *komendami*, a nie termami, bo to są części
samego Leana, służące do *używania* teorii typów, ale to nie są termy w teorii typów. Dlatego ich
nazwy zaczynają się od symbolu `#`. Gdy kursor znajduje się na linii kodu powyżej, Lean mówi nam (po
prawej), że term `2` ma typ `Nat` (`2 : Nat`), czyli, że jest liczbą naturalną, i to jest *jedyny*
typ, który ten term ma.

Tłumaczenie na ludzki: Mówiąc ogólnie, `X : Y`, gdzie `X` i `Y` to jakieś (być może złożone) termy,
czytamy po ludzku jako: "term `X` ma tylko typ `Y`, lub krócej, "`X` ma typ `Y`", a czasem "`X` jest
`Y`". Na przykład, wyrażenie `2 : Nat` możemy też przeczytać jako "`2` jest `Nat`-em". A ponieważ
typ `Nat` istnieje głównie po to, żeby mógł być używany jak typ liczb naturalnych, to `2 : Nat`
czytamy też jako "`2` jest liczbą naturalną".

Status i struktura osądów: Wyrażenie `2 : Nat` to *nie* jest term, tylko *stwierdzenie o tym, że*
term `2` ma typ `Nat`, czyli de facto stwierdzenie w języku będącym metajęzykiem względem języka
teorii typów. Takie stwierdzenia nazywamy *osądami* (ang. judgment). W zasadzie pełna ogólna postać
osądu to ...

`Γ ⊢ X : Y`

... gdzie `Γ` to *kontekst*, zawierający typy widocznych w danym momencie czy miejscu tekstu / kodu
zmiennych, `⊢` oznacza wyprowadzalność albo konstruowalność (jako poprawnego) osądu ze względu na
reguły składniowe języka teorii typów, a `X` i `Y` to termy takie, że `Y` jest typem. Na przykład,
...

`[A : Type, B : Type, X : A → B, Y : A] ⊢ X Y : B`

... gdzie zawartość kontekstu jest zapisana między nawiasami kwadratowymi, a term `Type` to stała
"wdudowana" w język teorii typów, to właśnie taki osąd. Dla porównania, ten fragment matematycznej
prozy ...

"Jeżeli `x` to liczba, to kwadratem `x` nazywamy taką liczbę, że ..."

... można by sformalizować w (poniżej częściowo przeze mnie zmyślonej wersji) teorii typów
wyprowadzając zgodnie z pewnymi prostymi regułami osąd ...

`[x : Liczba] ⊢ kwardat x := x * x : Liczba`

... o ile wcześniej zdefiniujemy odpowiednio stałą `Liczba` (stałych nie podajemy w kontekście,
ponieważ ich "sens" jest ... stały, a nie kontekstowy).

Rola formalnego kontekstu: W tym "jawnym kontekstowaniu" chodzi po prostu o to, żeby w osądach nie
było żadnych "niejasności", to znaczy żadnych symboli o nieokreślonym "statusie" albo "znaczeniu".

Metafora dotycząca kontekstowości, parametryczności, abstrakcyjności, reaktywności, interaktywności
i funkcyjności: O kontekście można i warto myśleć podobnie jak o funkcji, to znaczy jako o czymś w
rodzaju *interfejsu wejściowego* czegoś *zmiennopostaciowego*, co może się zmieniać w "reakcji" na
"bodźce" o z góry określonych typach, i co ze względu na te bodźce przyjmuje zawsze unikalną
"postać" (będącą rezultatem tej "reaktywnej przemiany"). Bo przecież kontekstowość nie istnieje bez
reaktywności, a reaktywność nie istnieje bez kontekstowości. Dlatego kontekst można też rozumieć
jako pewnego rodzaju "kategoryczne" połączenie z tym, co jakaś "struktura reaktywna" może "dostać" i
"przetworzyć" z "zewnątrz".

Ale tymi szczegółami dotyczącymi osądów nie musisz się za bardzo przejmować, ponieważ obsługiwaniem,
a czasem też pokazywaniem nam fragmentów kontekstu będzie się zajmował Lean.

W języku teorii typów są same termy: Każdy typ jest również termem! Ale nie każdy term jest typem!
Inaczej mówiąc, w języku teorii typów są tylko termy i jednocześnie z reguł syntaktycznych albo
"logiki" tego języka *wynikają* pewne *metajęzykowe fakty*, polegające na tym, że określone termy
mają określone typy, które to typy są również termami. Na przykład, `Nat` to jednocześnie term i
pewien typ, ale `2` to nie jest żaden typ, bo to jest *tylko* term. Podobnie w życiu, konkretna
bułka (albo, jak mówią filozofowie, jej "token") jest pewnym obiektem typu bułka, ale raczej nie
powiedzielibyśmy, że jest typem. Natomiast "typ bułka", to znaczy bułkę w ogólności, można, jeśli
się tylko chce, traktować jako pewnego rodzaju obiekt, tyle, że będzie to obiekt abstrakcyjny.

Nieskończona hierarchia typów: Tak przy okazji, term `Nat` jest typu `Type`, bo jest takim dosyć
zwyczajnym typem, ...
-/

#check Nat --> `Nat : Type`

-- ... natomiast term `Type` (będący typem) to tak naprawdę zapisany w skrócie term `Type 0`, który
-- z kolei jest typu `Type 1` ...

#check Type --> `Type : Type 1`

/-
... i tak dalej. Bo każdy typ jest termem, a każdy term ma (unikalny) typ. Mamy więc nieskończoną
hierarchię typów, ale mało co jest w niej ciekawe i nie jest to wcale niezbędny element języka
teorii typów.

Typy a zbiory i pojęcia: Typy są trochę jak zbiory i trochę jak pojęcia albo kategorie albo rodzaje,
ale nie całkiem, bo relacja bycia typem *nie* jest w Leanie przechodnia. Na przykład, ludzie są
ssakami, więc jeśli `x` jest człowiekiem, to `x` jest również ssakiem, ale chociaż `Nat : Type` i
`Type : Type 1`, to jednak `Nat` *nie* ma typu `Type 1`. Bo typ każdego termu, jak już wspominałem,
jest unikalny. Między innymi ten brak przechodniości odróżnia typy od abstrakcyjnych pojęć. Formalny
odpowiednik abstrakcyjnych pojęć (i jednocześnie teorii aksjomatycznych i kontrolowanej
wieloznaczności) w teorii typów spotkamy znacznie później i będą to tak zwane klasy typów.

Metafora: Jeżeli chcesz, możesz o typowaniu myśleć jako o czymś w rodzaju "etykietowania". Każdy
produkt w sklepie (term) ma unikalną etykietę (typ), i każda etykieta też jest pewnego rodzaju
produktem, ale poza tym ta analogia też się sypie, bo etykiety na produktach w sklepie nie mają
swoich etykiet, a poza tym nie są na sprzedaż. Ale jeżeli chcesz tak czasem myśleć, to śmiało.

Przypomnienie, po co to wszystko: To wszystko było dosyć suche, więc może powinienem teraz podjąć
próbę przywrócenia Twojej motywacji. Będziemy się uczyć między innymi logiki zdań i logiki
predykatów, aż do logiki wyższego rzędu, korzystając z *odpowiedniości Curry'ego-Howarda*. Pozwoli
nam ona uczyć się *jednocześnie* logik (liczba mnoga), programowania i podstaw formalnych (całej!)
matematyki.

Ceną, jaką musimy za to zapłacić, jest konieczność przyzwyczajenia się do tego, że pewne rzeczy
będziemy (z czasem coraz bardziej) postrzegali (niemal) jednocześnie z więcej niż jednej
perspektywy. To znaczy, będziemy rozmaite struktury i procesy (niemal) równocześnie interpretować na
więcej niż jeden sposób. Początkowo będzie Ci przez to trudniej, ale później dzięki takiemu
(wywołującemu czasem zawroty głowy) "wielowidzeniu" powinno się dzięki temu zrobić (znacznie)
łatwiej, niż gdybyś do tego wszystkiego próbowała podejść w bardziej tradycyjny sposób.

Nawiasem mówiąc, od pewnego momentu będziemy również zastanawiać się nad kwestiami istnienia,
statusu i charakteru rozmaitych *perspektyw*, *interpretacji*, czy *punktów widzenia*, między innymi
dlatego, że ważnych i niewykluczających się punktów widzenia czy perspektyw w psychologii — zarówno
tej akademickiej jak i tej stosowanej — nie brakuje. Szczególnie zaś będzie nas interesowało to,
kiedy, w jakim sensie i po co tego rodzaju "rzeczy" możemy *poprawnie* czy może raczej *zasadnie*
*wybierać*.

Być może zadałaś już sobie pytanie, dlaczego mielibyśmy się uczyć logik, programowania i podstaw
matematyki na kursie dotyczącym metod teoretycznych w *psychologii*?

*Logik* ponieważ, o czym zdążyliśmy się już przekonać, to będą nasze formalne narzędzia służące do
formalizacji rozumowań, co niewątpliwie jest jednym ze sposobów uprawiania analizy
(meta)teoretycznej. Ale w *psychologii stosowanej* logiki (liczba mnoga!) też są ważne. Na przykład,
jakieś, częściowo znane rodzaje logik odgrywają ważną rolę w procesie terapii, bo terapeuci często
próbują ułatwić swoim pacjentom odkrywanie *niespójności* w swoich zachowaniach i przekonaniach, a
poprawność w logikach oznacza właśnie między innymi (w każdej logice trochę inaczej rozumianą)
spójność.

*Programowania* będziemy się uczyć między innymi dlatego, że teorie psychologiczne bywają wyrażone w
postaci procedur symulacji, czyli w (wykonywalnym) kodzie, a zatem, żeby je dobrze zrozumieć, trzeba
mieć jakieś pojęcie o programowaniu. Poza tym na przykład terapia to przecież pomoc w
przeprogramowywaniu się. Zresztą typowe psychologiczne badanie "naukowe" polega na (konsensualnym)
programowaniu osób badanych za pomocą instrukcji.

A *podstaw matematyki* będziemy się uczyć dlatego, że niektóre z bardziej dopracowanych i relatywnie
dobrze uzasadnionych teorii psychologicznych mają nieprzypadkowo postać przynajmniej częściowo
formalną. Byłoby przy tym wspaniale, gdybyśmy nabrali pewnej orientacji w tym, na czym może polegać
*matematyzacja teorii* (to wcale nie musi być i zwykle nie jest ani formalizacja rozumowań, ani
tworzenie modeli w postaci procedur symulacji). Do tego trzeba jednak zacząć się oswajać z
rozmaitymi ważnymi rodzajami struktur matematycznych, czyli z szeroko stosowalnymi, ale niezbyt
naturalnymi w obsłudze i bardzo abstrakcyjnymi *pojęciami formalnymi*, takimi jak zbiór, funkcja,
relacja, porządek, monoid, czy kategoria.

To może mała powtórka?: Term to wyrażenie poprawne w języku teorii typów (zawartym w Leanie).
Poprawność wyrażenia, czyli jego "termowatość", poznajemy po tym, że (zgodnie z regułami
składniowymi języka teorii typów) to wyrażenie ma jakiś typ, czyli że jest typowalne (powtarzam się
tak, żeby Ci było łatwiej). Każdy typ jest termem, a fakt, że term (dany przez wyrażenie)`X` jest
typu (danego przez wyrażenie) `Y`, zapisujemy w postaci osądu (czyli "stwierdzenia, że" <w danym
kontekście, określającym typy wszystkich zmiennych występujących w wyrażeniach `X` i `Y`>) `X : Y`.

Użyteczność Leana z lotu ptaka: To, co będzie dla nas przede wszystkim robił Lean, będzie polegało
na:

- *ewaluacji*, którą od biedy można nazywać obliczaniem, polegającej na uwzględnianiu wyborów
  językowych, to znaczy definicji, i na redukcji aplikacji przez podstawianie,

- *typowaniu*, czyli na ustalaniu typów wyrażeń typowalnych albo na ustalaniu faktu, że jakieś
  wyrażenia nie są typowalne, czyli są błędne, czyli, że nie są termami,

Na przykład, to wyrażenie jest błędne, a wobec tego nie jest termem, bo nie ma typu, ponieważ Lean
nie wie, jak ma zastosować dodawanie do liczby `2` i *fragmentu tekstu*, którym jest term (określony
przez wyrażenie) `"2"`:
-/

#check 2 + "2" -- Lean sygnalizuje błędy w kodzie za pomocą podkreślenia falistą czerwoną linią.

/-
Wielofunkcyjność pojęcia funkcji: Zdecydowanie najważniejszym pojęciem będzie dla nas pojęcie
*funkcji*. Niektórzy (patrz na przykład https://youtu.be/zHU1xH6Ogs4?si=180Qh3iYBKSug9wH&t=50)
twierdzą, że to jest najważniejsze pojęcie w całej matematyce. Poza tym w psychologii też interesują
nas przede wszystkim pewne (dosyć szczególne) funkcje, to znaczy takie, które — w sposób zmieniający
się w czasie i nie dający się nigdy dokładnie przewidzieć (to jest ta ich szczególność) —
przekształcają bodźce w reakcje. Bo z perspektywy psychologii Ty czy ja jesteśmy między innymi
zmieniającymi się i nie do końca poznawalnymi *funkcjami typu `Bodziec → Reakcja`*.

Funkcje obliczalne i nieobliczalne: Przez pewien czas będziemy rozumieli funkcje tylko jako
*wykonywalne procedury komputerowe*, albo "formalne mechanizmy", albo po prostu *przepisy* (jak coś
z czegoś zrobić). Ale w matematyce rozważamy również funkcje, których w ten sposób nie da się
stosować, na przykład funkcje przekształcające liczby rzeczywiste w sposób nie dający się sprowadzić
do podstawiania nie są w tym sensie obliczalne, ponieważ posługiwanie się liczbami rzeczywistymi
wymaga w praktyce stosowania — co prawda algorytmicznych, ale jednak — przybliżeń.

Najprostszą funkcją, która coś robi z termami typu `Nat` (mówimy też, że ta funkcja "jest określona
na typie `Nat`"), jest funkcja identycznościowa, która akurat (prawie) nic nie robi. W Leanie możemy
ją zapisać używając słowa kluczowego `fun` (od angielskiego słowa oznaczającego radość <reagowania
⟦czyli bycia {relacji}⟧>) i symbolu przekształcania `=>`:
-/

#check fun (n : Nat) => n --> `fun n => n : Nat → Nat`

/-
Term występujący po symbolu przekształcenia `=>` to *ciało* funkcji. Mamy więc ciała definicji
(zapisane po symbolu `:=`) i ciała funkcji. Gdy umieścimy kursor na linii powyżej, Lean mówi nam, że
wyrażenie zapisane po komendzie `#check` jest poprawne, ponieważ podaje jego typ (`Nat → Nat`,
symbol `→` uzyskasz w Leanie pisząc `\to`).

Lean pozwala na pewne skrótowe zapisy i sam też je stosuje: Lean pokazuje nam tą funkcję inaczej, bo
tam, gdzie u nas jest napisane `(n : Nat)`, Lean pisze tylko `n`. Dzieje się tak dlatego, że taki
zapis jest również jednoznaczny, ale jest krótszy. Skoro w osądzie `fun n => n : Nat → Nat` term po
lewej od dwukropka ma typ `Nat → Nat`, to musi być funkcją, bo *typy strzałkowe* to dokładnie typy
*funkcji*. Skoro ta funkcja przekształca `Nat`-y w `Nat`-y (to właśnie znaczy `Nat → Nat`), to jej
*parametr* albo *wejście* (oznaczone tutaj jako `n`) musi być typu `Nat`, dlatego nie trzeba tego
pisać jeszcze raz. Choć może czasem na to nie wygląda, Lean stara się pomóc!

Pojęcie aplikacji: Tą funkcję możemy zastosować, podając obok niej term będący (wtedy, to znaczy w
ramach tej aplikacji) *argumentem* (aplikacji tej funkcji), do dowolnego termu typu `Nat` (dodając
konieczne w tym wypadku nawiasy wokół wyrażenia będącego funkcją):
-/

#eval (fun (n : Nat) => n) 3 --> `3`
-- Komunikat w oknie po prawej mówi nam, że rezultatem (`#eval` *oblicza rezultat* ewaluacji termu,
-- `#check` *tylko* ustala typ) tej aplikacji jest term `3`.

#eval (fun (n : Nat) => n) (2 + 2) --> `4`

/-
Mamy tutaj dwa *zapisane obok siebie* termy, z których pierwszy jest funkcją, a drugi jest termem o
typie pasującym do wejścia tej funkcji. Takie *zestawienia* termów *jako takie*, przed obliczeniem
wyniku, nazywamy *aplikacjami* (funkcji <do argumentów>).

Parametry i argumenty: Parametrami nazywamy zmienne będące wejściami funkcji, argumentami nazywamy
termy, do których aplikowane są jakieś funkcje. Parametr to własność samej funkcji, argument to
własność aplikacji. Argument staje się *wartością* parametru w ramach redukcji aplikacji
(działającej na zasadzie podstawiania).

Metafora funkcji jako dziurawego pudełka z mechanizmem: Funkcja-jako-program jest jak pudełko, które
ma zawsze dokładnie jeden "otwór wyjściowy" i co najmniej jeden "otwór wejściowy" (a tak naprawdę
zawsze dokładnie jeden, o czym kiedy indziej). Każdy z tych otworów ma określony "kształt" (czyli
typ), co sprawia, że nie można podawać funkcjom na wejściach czegokolwiek. Na przykład, nie
wsadzimy, nie uszadzając jej przy tym, (standardowej dorosłej) kury do otworu wejściowego w
kształcie (standardowego dorosłego) chomika. *Od środka* te otwory są oznaczone nazwami, które mogą
też występować w "przepisie" (czyli w ciele funkcji). Ten przepis czyta taki niewysoki, wąsaty i
szczupły facecik (czyli Lean <ten sam w każdej funkcji!>), który go (to znaczy ten przepis) stosuje,
kiedy go (to znaczy Leana) o to ładnie poprosimy.
-/

#check (fun (n : Nat) => n) 3 --> `(fun n => n) 3 : Nat`

/-
Jeszcze raz o interakcji aplikacji i typowania: Bo skoro `(fun (n : Nat) => n)`, które oznaczymy
tymczasowo jako `X`, jest typu `Nat → Nat`, a `3`, które oznaczymy tymczasowo jako `Y`, jest typu
`Nat`, to już samo zastosowanie tego pierwszego termu do tego drugiego, czyli zapisanie ich w tej
kolejności obok siebie, jeszcze *przed* obliczaniem wyniku, musi być (czymś wyrażającym albo
charakteryzującym coś) typu `Nat`: `X Y : Nat`. Mówiąc ogólnie (i używając przy tym <niejawnie,
jeżeli pominiemy to, że to ujawnię za chwilę w tym otaczającym nawiasie> w typowy dla tego rodzaju
wypowiedzi sposób *zmiennych* `X`, `Y`, `A` i `B`):

Jeżeli `X : A → B` i `Y : A`, to `X Y : B`.

To może powtórka?: Twoje zadanie to teraz objaśnić samej sobie, nie spiesząc się i robiąc to
możliwie szczegółowo, posługując się przy tym zarówno językiem technicznym jak i Twej własnej osoby
własnymi słowami, to ostatnie półformalne zdanie (to znaczy zdanie "Jeżeli `X : A → B` i `Y : A`, to
`X Y : B`" <tak, wiem, że te wymuszone przez moje powtarzanie się w tekście powtórki bywają
irytujące>).
-/

----------------------------------------------------------------------------------------------------
--                                                                             – Co znaczy "oswoić"?
--                                           – Jest to pojęcie zupełnie zapomniane – powiedział lis.
--                                                               – "Oswoić" znaczy "stworzyć więzy".
--
--                                                           "Mały Książę", Antoine de Saint-Exupéry

/-
Jeżeli jakiegoś termu, na przykład jakiegoś matematycznego twierdzenia (również twierdzenia będą u
nas termami!), chcemy *używać wielokrotnie*, to zwykle lepiej jest *nadać mu unikalną nazwę* i
posługiwać się tą nazwą, zamiast za każdym razem pisać dosłownie. Zresztą bez "mechanizmu
oznaczania" nasz kod stałby się szybko dla nas zwyczajnie nieczytelny. A "mechanizm oznaczania" albo
"nazywania" w Leanie działa na dwa sposoby.

Zmienne to oznaczenia miejsc do podstawiania: Jeden polega na używaniu nazw do oznaczania
*zmiennych*, czyli do *oznaczania miejsc w kodzie*, w które można coś *konsekwentnie wstawiać*. Bo
zmienne matematyczne są *powiązanymi _miejscami_ w formalnym zapisie*. Powtórzę to jeszcze raz, bo
to jest ważne:

*Zmienne są arbitralnie nazwanymi kolekcjami miejsc w kodzie i służą do korzystania z podstawiania*.

Dwuwymiarowość struktury funkcji jako przepisu: Napisałem, że zmienne są *kolekcjami* miejsc ("do
wypełnienia" odpowiednimi termami), ponieważ ta sama zmienna może wystąpić w danym fragmencie kodu w
kilku miejscach. Dlatego warto sobie wyobrazić albo wręcz narysować, że te miejsca w ciele, w
których występuje ta sama nazwa / zmienna, są połączone przewodami z tak samo nazwanym wejściem. Na
przykład, to ...
-/


#check fun (m : Nat) (n : Nat) => m + n

#eval (fun (m : Nat) (n : Nat) => m + n) 2 2 --> `4`

/-
... jest poprawna (bo Lean nie zgłasza błędów) funkcja dwuargumentowa, dodająca dwie liczby
naturalne. Gdyby nie to, że język, którego tu używamy, służy do tworzenia tekstu *jednowymiarowego*,
moglibyśmy się tutaj pozbyć nazw zmiennych i zastąpić je dwoma *przewodami*, jednego łączącego lewe
wystąpienie symbolu `m` z `m` występującym po prawej i drugiego łączącego wystąpienia `n`. Jeżeli
zastanawiasz się, jak mógłby wyglądać taki całkiem formalny "tekst dwuwymiarowy", to możesz zerknąć
na przykład na obrazki pojawiające się tutaj: https://tinyurl.com/isdcscup.

Oznaczanie permanentne: Drugim dostępnym w Leanie sposobem nazywania jest *definiowanie stałych*.

I tak, w tym fragmencie kodu, w którym nie ma definicji, ...

`(fun (n : Nat) => n)`

... występuje jedna wybrana przez nas arbitralnie nazwa, `n`, bo pozostałe symbole są już częścią
języka (i metajęzyka), którego tu używamy. Ta nazwa oznacza tutaj *wejście* funkcji i taką nazwę
nazywamy *parametrem*. Ta nazwa "zachowuje się" w ciele tej funkcji jak *zmienna*, bo właśnie taka
jest. Przecież ta funkcja służy do tego, żeby uzyskać coś z czegoś, a kiedy ją do tego celu
stosujemy, to `n` *tymczasowo* "staje się" tym, co podajemy jako argument aplikacji. To znaczy, że
*obliczenie rezultatu* aplikacji `(fun (n : Nat) => n) 3` polega na tym, że obliczamy wartość ciała
(tu tylko `n`) po *podstawieniu* `3` w miejsce *każdego wystąpienia* zmiennej `n`. I właśnie w tym
znaczeniu ta nazwa służy tutaj tylko do oznaczenia miejsc w kodzie, w których coś (odpowiedniego
typu) może być konsekwentnie podstawione.

A zatem sam początek specyfikacji funkcji, to znaczy sam fragment `(fun (n : Nat) =>` (nie będący
jeszcze termem), możemy czytać jako: term, który pojawi się po symbolu przekształcania `=>`, jest
tylko częściowo określony, albo "nie całkiem konkretny", albo po prostu parametryczny czy
abstrakcyjny, ponieważ zawiera zmienną `n` o typie `Nat`. Mówiąc najkrócej, `fun` sygnalizuje
początek *tekstu do używania przez podstawianie*.

No więc to jeden sposób, polegający na *uzmiennianiu* (inaczej *parametryzowaniu*, *abstrahowaniu*
albo *robieniu z czegoś funkcji czegoś* albo nadawaniu charakteru *reaktywnego*, *interaktywnego*
czy *zmiennopostaciowego* <to wszystko jest to samo!>), w jaki będziemy używali nazywania (zgadza
się, to była częściowo powtórka). Drugi to *definiowanie nowych stałych*.

Ogólna struktura definicji: Tak, używając słowa kluczowego `def`, *definiujemy stałą* o *nazwie*
`trzy` (to jest tak zwane definiendum), o *typie* `Nat`, i o *wartości* (a to jest tak zwany
definiens) będącej termem `3`:
-/

def trzy : Nat := 3

-- Poza słowem kluczowym `def` widzimy tu jeszcze *główny dwukropek* i *symbol definiowania* `:=`.
-- Czytamy to po prostu jako: definiuję (`def`) stałą o nazwie `trzy` i typie `Nat` jako równą
-- (`:=`) termowi `3`.

#check trzy --> `trzy : Nat`

#eval trzy --> `3`

-- A w taki sposób możemy nadać raz na zawsze unikalną nazwę naszej *anonimowej* (bo tak nazywamy
-- termy o postaci `(fun ...)`) funkcji, będącej identycznością na `Nat`-ach:

def idnat : Nat → Nat := fun (n : Nat) => n

#check idnat --> idnat : Nat → Nat

#eval idnat 3 --> `3`

/-
Zadanie 1: W osobnym pliku o rozszerzeniu `.lean` spróbuj napisać definicję stałej `idnat` z
pamięci, a jak Ci się to uda, objaśnij jej strukturę używając do tego terminów technicznych: "słowo
kluczowe", "symbol definiowany" (inaczej definiendum), "stała", "główny dwukropek", "funkcja",
"parametr", "zmienna", "typ", "typ funkcyjny", "term", "symbol definiowania", "symbol
przekształcania", "ciało *definicji*" (tak nazywamy definiens) i "ciało *funkcji*". Przy okazji
przypominam, że to, co tu robimy, polega w niemałym stopniu na *uczeniu się obcego języka*; dlatego
powtarzanie (i powtarzanie się) jest takie ważne. Jeśli będziemy się (razem!) powtarzać, będzie nam
coraz łatwiej, a jeśli nie będziemy, będzie coraz trudniej.

Przestawialność głównego dwukropka: *Taką samą* definicję (ale wybierając nową nazwę, bo `idnat`
jest już zajęta) możemy też napisać korzystając z tego, że Lean pozwala nam "wyrazić funkcyjność"
bardziej skrótowo. Formalnie, polega to na przestawianiu głównego dwukropka na miejsce strzałki w
typie (zmieniłem nazwę na `idnat'`):
-/

def idnat' (n : Nat) : Nat := n

/-
To *taka sama* definicja, tylko *inaczej zapisana*. Być może początkowo będzie dla Ciebie
dezorientujące, że nie ma tutaj słowa kluczowego `fun` ani symbolu przekształcania. Ponieważ po
nazwie stałej (`idnat'`) pojawia się tu specyfikacja parametru (`(n : Nat)`), to Lean rozumie, że
definiujemy *funkcję* (z `Nat`-ów). A wobec tego rozumie też, że po głównym dwukropku musi być typ
*rezultatu* — dlatego Lean nie potrzebuje tutaj strzałki. I żeby ta funkcja była w pełni określona,
Lean musi tylko poznać jej ciało, które zapisaliśmy po symbolu definiowania. I właśnie tak, mówiąc w
maksymalnym skrócie, działa przestawialność głównego dwukropka w definicjach funkcji.

Zadanie 2: Powtórz sobie proszę tą ostatnią definicję w sposób podobny do tego, w jaki to należało
zrobić w zadaniu 1.

Zasięg nazw zmiennych: Nazwy parametrów funkcji są widoczne jako takie tylko wewnątrz ciała funkcji,
dlatego wprowadzając metaforę funkcji jako pudełka z wewnętrznym mechanizmem napisałem, że te nazwy
widać *od środka*. Ciało funkcji to ta część definicji funkcji, która "coś robi" i która pojawia się
po symbolu definiowania `:=` albo po symbolu przekształcania `=>`. W szczególności, `n` nie jest tu
"konkretnym" termem, tylko *oznaczeniem wejścia i kolekcji miejsc w ciele*; tylko maleńkie ciałko
funkcji `idnat`, kiedy na skutek ewaluacji przetwarza jakiś podany jako argument na wejściu term,
"widzi" to `n` jako *jakiś* term typu `Nat`:
-/

#check n

-- Użycie nazwy poza jej zasięgiem: Lean sygnalizuje tutaj błąd, bo jak dotąd symbol `n` ma
-- określony typ tylko w ciałach funkcji `idnat` i `idnat'`.

-- A to jest funkcja dodająca do dowolnej liczby naturalnej liczbę `1` (tym razem inaczej nazwałem
-- parametr, żeby zilustrować fakt, że parametry możemy nazywać niemal dowolnie):

def nast (liczba : Nat) := liczba + 1

#eval nast 4 --> `5`

-- Przykładowe osądy: Nawiasem mówiąc, gdy chcemy tylko sprawdzić, czy jakaś — być może
-- parametryczna — konstrukcja jest termem określonego typu, ale nie chcemy definiować nowych
-- stałych, wygodnie jest używać słowa kluczowego `example` (które służy w Leanie do zapisywania
-- osądów, które w wersji teoriotypowej podałem w komentarzach):

example : Nat := 3               -- `[] ⊢ 3 : Nat`

example (n : Nat) : Nat := n + 1 -- `[n : Nat] ⊢ n + 1 : Nat`

/-
Relacja między zwykłymi osądami i definicjami: To zatem taka *definicja bez definiendum*, co można
zobaczyć porównując ten przykład z definicją stałej `nast`. Z tej perspektywy to, co jest przed
głównym dwukropkiem, jest zawartością kontekstu, a to, co za nim, to typ "osądzanego" termu. Leanowe
`example (n : Nat) : Nat := n + 1` to teoriotypowe `[n : Nat] ⊢ n + 1 : Nat`, gdzie w obu
przypadkach `Nat` i `+` to wcześniej zdefiniowane stałe, dlatego nie ma potrzeby ani sensu wymieniać
ich w kontekście (czyli "interfejsie" istniejącym dla *zmiennych zastosowań*).

Różne sposoby prezentacji typu funkcji: Funkcje `idnat` i `nast` mają ten sam typ (pomijając nazwy
parametrów, które nie decydują o tożsamości funkcji), ale Lean pokazuje te typy inaczej, bo stara
się uszanować konwencje zapisu, które wybraliśmy na etapie definiowania:
-/

#check idnat --> `idnat : Nat → Nat`
#check nast  --> `nast (liczba : Nat) : Nat`

-- Gdy używamy takiej składni (dopisując z przodu `@`), Lean pokazuje typy w sposób w pewnym sensie
-- kanoniczny:

#check @idnat --> `idnat : Nat → Nat`
#check @nast  -->  `nast : Nat → Nat`

-- (Nawiasem mówiąc, mówimy, że `idnat` jest funkcją z `Nat`-ów do `Nat`-ów, lub że jest funkcją
-- posyłającą `Nat`-y w `Nat`-y albo jest endofunkcją na typie `Nat`, albo jest mapowaniem `Nat`-ów
-- w `Nat`-y).

----------------------------------------------------------------------------------------------------
-- UOGÓLNIONA IDENTYCZNOŚĆ I CURRY

/-
Nie będziemy tego prędko używać, ale pomyślałem sobie, że mógłbym Ci chociaż raz pokazać derywację
nietrywialnego osądu.

Reguła wprowadzania zmiennej w teorii typów: Jeżeli symbol `typ` nie jest zajęty, to można go
arbitralnie *uznać za zmienną* oznaczającą jakiś typ (symbol `Type` należy już do języka teorii
typów). W kontekście `[typ : Type]` symbol `term` nie jest jeszcze zajęty, dlatego można go w tym
kontekście uznać za zmienną (bliżej nieokreślonego) typu `typ`. Wreszcie ze względu na kontekst
`[typ : Type, term : typ]` symbol `term` jest (jakimś) termem typu `typ`, a zatem możemy "osądzić",
że:

`[typ : Type, term : typ] ⊢ term : typ`

Reguła abstrahowania w teorii typów: Gdy mamy jakiś osąd zawierający w kontekście jakieś zmienne,
możemy *jawnie abstrahować* od tych zmiennych, bo właśnie na tym, to znaczy na *abstrahowaniu* od
jakiejś własności albo obiektu, czyli na *parametryzowaniu wyrażen*, polega *robienie* (z czegoś)
*funkcji* (czegoś):

`[typ : Type] ⊢ (fun (term : typ) => term) : typ → typ`

Abtrahowanie przez wchłanianie: Czy widzisz, jak zmienna "przeszła" z kontekstu na prawo i stała się
pewną częścią, to jest "interfejsem wejściowym" termu parametrycznego? Na tym polega abstrahowanie /
parametryzowanie / uzmiennianie (można to rozmaicie nazywać i rozumieć) termów. I z konieczności
zmienił się też typ typowanego w ramach osądu termu. Została nam do zrobienia ostatnia abstrakcja:

`[] ⊢ (fun (typ : Type) => (fun (term : typ) => term)) : (typ : Type) → (typ → typ)`

To jest już dosyć złożona konstrukcja, bo to jest *funkcja zwracająca funkcję*, którą zdefiniujemy w
Leanie tym razem nie korzystając z udogodnień wynikających z przestawialności głównego dwukropka:
-/

def uid : (typ : Type) → (typ → typ) := (fun (typ : Type) => (fun (term : typ) => term))

-- Alternatywne sposoby zapisu: Mogłem taką samą funkcję zdefiniować też znacznie prościej, pisząc
-- tak, ...

def uid' (typ : Type) (term : typ) : typ := term

-- .. a nawet pozbywając się głównego dwukropka i typu rezultatu, ...

def uid'' (typ : Type) (term : typ) := term

/-
... bo Lean może się tutaj sam domyślić typu rezultatu, skoro *w kontekście tej parametryzacji* term
`term` musi mieć typ `typ` (hm). Ale w tym momencie jest ważne, żeby wszystko było widać, tak jak to
ma miejsce w przypadku zapisu definicji `uid`.

Zadanie 3: Przepisz *na kartce* definicję stałej `uid`. Następnie *dorysuj* przewody w taki sposób,
że każde pierwsze wystąpienie każdej zmiennej będzie połączone z każdym późniejszym wystąpieniem tej
samej zmiennej osobnym przewodem. Ale uwaga, te połączenia nie mogą przechodzić przez symbol
definiowania `:=`. To znaczy, że masz dorysować dwie grupy połączeń — te w specyfikacji typu (bo tam
jest zmienna `typ`) i te w zapisie funkcji (tam są dwie zmienne, `typ` i `term`). W ten sposób
pojawią się 4 przewody, gdzie jedna para będzie związana z cienką strzałką w typie, a druga z grubą
strzałką w kodzie funkcji. Gdy te przewody się pojawią, to nazwy zmiennych staną się zbędne, a
"funkcjonalność" całej tej struktury będzie widoczna jak na dłoni (albo na kartce).

Funkcja `uid` to *uogólniona* identyczność, ponieważ ta identyczność działa dla dowolnego typu (o
ile to typ typu `Type`):
-/

#eval uid Nat 3 --> `3`

#eval uid String "3" --> `"3"`, typ `String` jest typem *tekstów*

/-
Jak widać, funkcja `uid` *działa jak* funkcja *dwu*argumentowa, której pierwszym argumentem musi być
term oznaczający typ, a drugim musi być term typu będącego pierwszym argumentem.

Potęga typów zależnych: Ten fakt, że *typ drugiego argumentu zależy od wartości pierwszego*,
sprawia, że funkcja `uid` ma *typ zależny*. To właśnie dzięki obecności typów zależnych można w
teorii typów formalizować w sposób względnie naturalny *całą matematykę*, a więc też *wszystko*, co
da się *zmatematyzować*, a więc też w pewnym sensie *wszystko*, co da się powiedzieć i pomyśleć
*jasno*.

Przetwarzanie na etapie aplikacji: To, że mamy tu do czynienia z typem zależnym, sprawia, że
występuje tu coś w rodzaju "równoległej funkcyjności" w wymiarze termu i w wymiarze typu. Być może
najłatwiej jest zrozumieć, jak to działa, przyglądając się krok po kroku procesowi ewaluacji jednej
z ostatnich aplikacji (używam tu komendy `#check`, żeby pokazać te etapy z typowaniem zrobionym
przez Leana i z podświetlaniem składni):
-/

#check @uid                                                   -- `uid : (typ : Type) → typ → typ`

#check uid Nat                                                -- `uid Nat : Nat → Nat`

#check uid Nat 3                                              -- `uid Nat 3 : Nat`

-- dla Leana to oznacza, po rozpakowaniu definicji stałej `uid`:

#check (fun (typ : Type) => (fun (term : typ) => term)) Nat 3 -- `... : Nat`

-- Przebieg redukcji aplikacji: W ramach ewaluacji najpierw *redukujemy* (czyli jakby "upraszczamy")
-- pierwszą aplikację, wstawiając pierwszy argument (tutaj `Nat`) we wszystkie miejsca wystąpień
-- pierwszej zmiennej (tutaj `typ`). Dlatego można też powiedzieć, że ten argument "spływa po
-- przewodach o nazwie `typ`":

#check (fun (term : Nat) => term) 3                           -- `... : Nat`

-- Następnie tak samo redukujemy tą ostatnią aplikację:

#check 3                                                      -- `3 : Nat`

-- I na tym kończy się ewaluacja wyjściowej aplikacji, bo nie ma już nic więcej do zredukowania.

/-
Curring: Zwróć proszę uwagę, że aplikacja `uid` do *jednego* argumentu `Nat` jest również termem, a
to oznacza, że ta funkcja jest *jednocześnie* dwuargumentowa i jednoargumentowa. Jeżeli podamy jej
tylko jeden argument, to zwraca funkcję jednoargumentową dopasowaną do tego argumentu; jeżeli podamy
jej dwa, to ta powstająca z pierwszego argumentu funkcja będzie "się stosowała" do drugiego
argumentu. Tak działa *currying*, po polsku nazywany *rozwijaniem funkcji*.

Wreszcie, o czym już chyba wspominałem, ta funkcja ma również *funkcyjność* (inaczej parametryczność
/  zmiennościowość / abstrakcyjność) *w typie*, co widać po tym, jak wyżej ("automatycznie") zmienia
się typ termu `uid`, gdy obok niego występuje `Nat`.

Zadanie 4: Nie spiesz się, proszę, bo gdzie się człowiek spieszy, tam się diabeł cieszy.

To może na koniec wiersz? Ten jest zatytułowany "O przestawialności głównego dwukropka czyli
abstrahowaniu / parametryzowaniu / uzmiennianiu / "funkcjonowaniu" / zmiennopostaciowości /
interaktywności / reaktywności w osądach dotyczących funkcji o typach zależnych":
-/

-- _O przestawialności głównego dwukropka czyli_
-- _abstrahowaniu / parametryzowaniu / uzmiennianiu_
-- _/ "funkcjonowaniu"_
-- _/ zmiennopostaciowości / interaktywności / reaktywności_
-- _w osądach dotyczących funkcji o typach zależnych_

example : (typ : Type) → (typ → typ) := (fun (typ : Type) => (fun (term : typ) => term))

example (typ : Type) : typ → typ := (fun (term : typ) => term)

example (typ : Type) (term : typ) : typ := term

/-
`[typ : Type, term : typ] ⊢ term : typ`

`[typ : Type] ⊢ (fun (term : typ) => term) : typ → typ`

`[] ⊢ (fun (typ : Type) => (fun (term : typ) => term)) : (typ : Type) → (typ → typ)`

(Borysław Paulewicz, Kraków, 2026)
-/
