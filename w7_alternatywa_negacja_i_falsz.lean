----------------------------------------------------------------------------------------------------
-- ALTERNATYWA, NEGACJA I FAŁSZ

variable (p q r : Prop)

-- Implikacja to typ pewnego rodzaju funkcji, to znaczy takiej, która przekształca dowody jakiegoś
-- zdania w dowody jakiegoś (być może innego) zdania. Skoro to jest typ funkcji, to również jakiegoś
-- *procesu*. Koniunkcja to typ *statycznej* struktury danych, konkretnie typ uporządkowanych par
-- dowodów zdań. W praktyce kodowania ta różnica sprowadza się do tego, że funkcje da się stosować
-- do czegoś, a koniunkcji jako takich (jako takich, bo *człon* koniunkcji może być funkcją), choć
-- można *ich używać*, się nie da. Podobnie jak "zwyczajne" funkcje, implikacje coś "robią" (de
-- facto naszymi rękami), i może właśnie (między innymi) dlatego oznaczamy jedne i drugie za pomocą
-- strzałki. Koniunkcja to bardziej takie bycie razem (albo obcowanie). W naszej logice prawda
-- również nic nie robi, bo tylko jest i nie ma wewnętrznej struktury. Dlatego można właściwie
-- powiedzieć, że prawda jest tutaj byciem lub bytem jako takim.

----------------------------------------------------------------------------------------------------
-- FAŁSZ

-- Istnieje również zdanie ...

#check False -- False : Prop

-- ... które ma tą właściwość, że *nie istnieje dowód tego zdania*. A więc to - raz na zawsze -
-- *tylko* (puste) zdanie, znane też, szczególnie fanom pewnego osobnika, zdaje mi się, szukającego
-- swojego miejsca na ślepo tam, gdzie niczego nie ma, jako fake news.

-- Technicznie, ta własność polega na tym, że `False` jest typem, który z definicji, albo
-- aksjomatycznie, nie posiada konstruktora. Dla porównania, (uniwersalnym i podstawowym)
-- konstruktorem dowodów koniunkcji jest wbudowana w Leana funkcja `And.intro`. W przypadku typu
-- `False` nie ma niczego takiego. Termy mające typ implikacji konstruujemy za pomocą słowa
-- kluczowego `fun`, termy mające typ koniunkcji za pomocą `And.intro`, term typu `True` jest tylko
-- jeden i jest nim konstruktor bezargumentowy `True.intro`, a `False` jest tym, czym jest, właśnie
-- dlatego, że ten typ nie ma konstruktora.

-- (Może masz ochotę umieścić kursor nad stałą `False`, występującą po komendzie `#check`, nacisnąć
-- prawy klawisz myszy i wybrać opcję "Przejdź do definicji"?)

-- Prawda wynika (pusto, bo w sposób, który nie polega na korzystaniu z dowodu innego niż zawsze
-- dostepny dowód `True`) ze wszystkiego; z `False` wynika wszystko (w dodatku jeszcze bardziej
-- pusto, chociaż *pozornie* niepusto):

example : False → p := fun (hF : False) => hF.elim

-- Ponieważ w tym dowodzie w ciele funkcji anonimowej pojawia się zastosowanie zasady eliminacji dla
-- fałszu, które jest wywołane na rzecz termu `hF` typu `False`, to może się wydawać, że taki term
-- jednak w jakiś sposób istnieje. Ale fałsz w tej logice nie istnieje, albo istnieje tylko
-- wirtualnie. Symbol `hF` oznacza tutaj *tylko* parametr funkcji, a zatem *zmienną*. Żeby parametr
-- był *dobrze określony*, jego typ *nie* musi być zamieszkany; wystarczy, żeby *typ parametru był
-- termem* (będącym oczywiście typem). Czytamy to, trochę niezgrabnie:
--
-- Czy na przykład (`example :`) typ `False → p` ma term zapisany po symbolu definiowania?
--
-- W ten sposób sprawdzamy nie tylko typowalność termu, ale również to, czy dany term ma pewien
-- *podany jawnie* typ, tutaj akurat typ `False → p`. Możemy używać tej konwencji we wszelkich
-- dowodach, na przykład (pominąłem tym razem nawiasy wokół specyfikacji parametru, bo tak czasami
-- można):

example : p → p := fun hp : p => hp

-- Skoro Lean nie narzeka, to term `fun hp : p => hp` jest poprawnym dowodem zdania `p → p`.

-- Można to zapisać jeszcze krócej, bo Lean umie tu wywnioskować typ parametru:

example : p → p := fun hp => hp

-- To samo można udowodnić też tak, bo dowód tego twierdzenia to szczególny przypadek funkcji
-- identycznościowej (na dowodach), która (w postaci uogólnionej) nazywa się w Leanie `id`:

example : p → p := id

-- Ale już wróćmy do fałszu. Aksjomatyczną konwencję, że z fałszu wynika wszystko, czyli, że (zawsze
-- tylko hipotetyczny) term typu `False` *mógłby* zostać użyty, żeby udowodnić dowolne zdanie,
-- nazywamy *zasadą eksplozji dedukcyjnej*, a po łacinie ex falso (sequitur) quodlibet. Nie ma w tym
-- chyba nic szczególnie intuicyjnego, może poza tym, że *nie da się wykazać, że nie jest prawdą*,
-- że `False → p`, ponieważ nie da się nigdy wywołać tego typu funkcji i przekonać się w ten sposób,
-- że ta funkcja nie działa, bo żaden term typu `False` nie istnieje i wobec tego nie ma niczego, do
-- czego można by funkcję tego typu aplikować. Tego rodzaju implikacje są zatem zawsze spełnione
-- pusto.

----------------------------------------------------------------------------------------------------
-- NEGACJA

-- Negacja to (nie tylko) w Leanie "tak naprawdę" *implikacja* do zdania/typu `False`. Symbol
-- negacji `¬` uzyskasz pisząc `\neg`.

#check ¬p -- ¬p : Prop

-- Jeśli umieścisz kursor nad termem `¬p`, występującym po komendzie `#check`, to Lean pokaże Ci
-- okno pomocy, w którym wyjaśni, że negacja to właśnie implikacja do fałszu w przebraniu zwięzłej
-- notacji. Dlatego na początku warto, widząc termy takie jak `¬p`, przypominać sobie, że to tylko
-- inaczej zapisany term `p → False`. Inaczej mówiąc, w naszej logice negację `p` można odczytać
-- jako implikację: Gdyby `p` było prawdą, to *byłoby coś niemożliwego*.

-- A skoro z fałszu wynika każde zdanie, negacja jakiegoś zdania to implikacja z tego zdania do
-- fałszu, a implikacja to funkcja, którą można aplikować, uzyskując term typu będącego następnikiem
-- tej implikacji, to nie tylko możemy *aplikować negacje*, ale również ze sprzeczności wynika
-- wszystko. Niekoniecznie od razu to widać, ale można to łatwo udowodnić.

-- Zadanie 1: Zastąp `sorry` aplikacją dowodu/funkcji/termu typu zdaniowego `¬p` do dowodu/termu
-- typu zdaniowego `p`. Musisz tylko wydobyć te (hipotetyczne) dowody z (hipotetycznego) dowodu
-- koniunkcji, którym jest `h`, i zapisać je w odpowiedniej kolejności, tak jak to robiliśmy
-- wcześniej, używając (dowodów) koniunkcji w dowodach. Ponieważ (czysto hipotetyczny) rezultat tej
-- aplikacji jest typu `False`, to wywołanie na rzecz (czysto hipotetycznego) termu tego typu tak
-- zwanej składowej `elim` (to właśnie tutaj robimy) pozwala udowodnić każde zdanie.

example : (p ∧ ¬p) → q := (fun h : (p ∧ ¬p) => (sorry).elim)

-- I to jest wszystko, co trzeba wiedzieć o negacji. Może warto tylko dodać, że z tej perspektywy
-- negacja to niemal dosłownie droga doNikąd i zarazem Pusta obietnica.

-- Widzimy więc, choćbyśmy nawet nie chcieli, że - całkiem dosłownie - w każdej negacji kryje się
-- fałszywość. A także Absolutny Brak, przez co negacja odpowiada temu, co według św. Tomasza z
-- Akwinu jest istotą Grzechu.

-- I jak tu nie popaść w (niekoniecznie teistyczny <i czy aby na pewno taki całkiem pop?>)
-- mistycyzm? No wiem, że co. Że co?!

----------------------------------------------------------------------------------------------------
-- ALTERNATYW(K)A

-- Jeżeli koniunkcja to takie jakby bycie razem, albo współbycie (albo obcowanie), to alternatywa to
-- taki jakby *wybór* albo *możliwość*, a może nawet wręcz najprostsza i najbardziej abstrakcyjna
-- postać *niepewności*.

-- Symbol alternatywy `∨` uzyskasz w Leanie pisząc `\or`. Zdanie o postaci alternatywy można
-- udowodnić na dokładnie dwa sposoby: albo dostarczając dowód jej lewego członu, albo prawego. A
-- więc bliżej nieokreślony dowód alternatywy jest w pewnym sensie bardziej nieokreślony niż bliżej
-- nieokreślony dowód koniunkcji.

-- Zadanie 2: Uzupełnij dowód, zastępując `sorry` aplikacją (do wiadomo czego) pierwszego z dwóch
-- wbudowanych w Leana konstruktorów dowodu alternatywy, to jest `Or.inl` ...

example : p → p ∨ q := fun hp : p => sorry

-- ... a następnie, domyślając się, jak nazywa się drugi konstruktor alternatywy, uzupełnij
-- brakujący kod tutaj:

example : q → p ∨ q := sorry

-- Ponieważ wiedząc tylko, że mamy *jakiś* dowód alternatywy, *nie wiemy*, czy to jest dowód jej
-- lewego członu, czy prawego, to żeby coś wynikało z *samej* alternatywy, musi wynikać z *każdej* z
-- tych dwóch *możliwości*.

-- Zadanie 3: `Or.elim`, czyli implementacja (jedynej) reguły użycia (dowodu) alternatywy, to
-- funkcja (niby tylko pozornie, ale skoro funkcjonalnie, a to jest matematyka, to też jednocześnie
-- "nieporoznie") trójargumentowa. Skoro ta funkcja pozwala używać (dowodów) alternatyw (w
-- dowodach), to musi być trójargumentowa, bo musi dostać dowód alternatywy, a także dowody
-- wynikania tego samego zdania z jej obu członów. Uzupełnij dowód zastępując `sorry` widocznymi w
-- tym fragmencie kodu hipotetycznymi dowodami implikacji `p → r` i `q → r`:

example : (p → r) → (q → r) → (p ∨ q → r) :=
  fun hpr : p → r =>
    fun hqr : q → r =>
      fun hporq : p ∨ q => Or.elim hporq sorry

-- Mamy tutaj potrójnie zagnieżdżoną funkcję, czyli funkcję, która zwraca funkcję, która zwraca
-- funkcję, bo mamy trzy implikacje do "obsłużenia" za pomocą anonimowych funkcji:
--
-- `(p → r) → ...`, `(q → r) → ...` i `p ∨ q → r`.
--
-- Dlatego, żeby zwiększyć czytelność kodu, zastosowałem wcięcia. Z (hipotetycznych) dowodów
-- implikacji `p → r` i `q → r` tylko tu (potencjalnie) korzystamy; nie musimy ich *tutaj*
-- udowadniać, bo ich dowody mamy *dostawać* na wejściu tej funkcji.

-- I to jest w zasadzie wszystko, co trzeba wiedzieć o (logicznej) alternatywie!

-- Zadanie 4, dla osób zbyt ambitnych:

example : (p → q) → (¬q → ¬p) := sorry

-- Odrobina pomocy: Żeby udowodnić implikację `(p → q) → (¬q → ¬p)`, której poprzednikiem jest
-- implikacja `(p → q)`, trzeba skonstruować funkcję anonimową, która z dowolnego dowodu
-- zdania/termu typu `(p → q)` będzie robić dowód zdania/term typu `(¬q → ¬p)`. Żeby zaś (w
-- hipotetycznym kontekście, w którym mamy dowód `(p → q)`) udowodnić zdanie `(¬q → ¬p)`, trzeba
-- skonstruować funkcję anonimową, która z dowolnego dowodu zdania `¬q` zrobi dowód zdania `¬p`. A
-- żeby (w <hipotetycznym> kontekście dowodów `p → q` i `¬q`) udowodnić zdanie `¬p`, które jest
-- również implikacją, ale do fałszu, trzeba z dowolnego dowodu zdania `p` (sic!) zrobić (czysto
-- hipotetyczny) dowód zdania `False`. Na tym etapie konstrukcji dowodu kontekst to dowody zdań:
-- `p → q`, `¬q` i `p`. Skoro ten ostatni term jest *zawsze* tylko hipotetyczny, to *jedynym*
-- sposobem, w jaki można go (na niby) uzyskać, jest *aplikacja dowodu jakiejś negacji* (będącego
-- funkcją) do dowodu zdania w tej negacji negowanego. Powtórzę to jeszcze raz, bo to jest ważne:
-- uzyskanie (wirtualnego) termu typu `False` *zawsze* polega na *zastosowaniu negacji*.

-- No to zadajmy sobie teraz pytanie: W jaki sposób w kontekście tym razem już dla wygody
-- pooznaczanych hipotetycznych dowodów: `h : p → q`, `nq : ¬q` i `hp : p`, można uzyskać term typu
-- `False`? Wystarczy zastosować dowody będące implikacjami, za każdym razem do jedynego termu, do
-- którego się w ogóle da: `h hp : q`, a skoro `¬q` to `q → False`, to `nq (h hp) : False`.

-- Dowodem twierdzenia-implikacji `(p → q) → (¬q → ¬p)`, którego następnikiem jest tak zwana
-- implikacja *przeciwstawna* (do implikacji będącej poprzednikiem tego twierdzenia), inaczej
-- *kontrapozycja*, musi być funkcja potrójnie zagnieżdżona, bo mamy tu zdanie o postaci implikacji,
-- której następnikiem jest implikacja, której następnikiem jest również implikacja (i jednocześnie
-- negacja).

-- Zadanie 5: To ważny na tym etapie dowód, dlatego proszę, żebyś zrobiła go na *trzy* sposoby.
-- Pierwszy to jako dowód w trybie interaktywnym. Gdy już Ci się uda, spróbuj sobie przynajmniej
-- *opowiedzieć*, co się tam po kolei dzieje. Drugi to dowód napisany wprost, w postaci potrójnie
-- zagnieżdżonej funkcji anonimowej. To też spróbuj sobie objaśnić po zrobieniu. A trzeci, być może
-- wlaśnie tu szczególnie cenny, to dowód zapisany ręcznie na kartce, w postaci objaśnienia
-- mówiącego o tym, czym są implikacje (funkcjami przekształcającymi dowody zdań w dowody zdań) i
-- jak zmienia się kontekst (widocznych parametrów /  zmiennych / hipotetycznych termów), kiedy
-- "wchodzimy" w tym dowodzie "w ciała" coraz bardziej zagnieżdżonych funkcji.

----------------------------------------------------------------------------------------------------
-- NALEŻĄ SIĘ GRATULACJE

-- Znasz już podstawy logiki zdań w wersji konstruktywnej i wiesz trochę o programowaniu funkcyjnym,
-- a także o podstawach całej matematyki. Tą wiedzę i te umiejętności możesz odtąd samodzielnie
-- utrwalać i rozwijać korzystając między innymi z niezawodności asystenta dowodzenia Lean.
