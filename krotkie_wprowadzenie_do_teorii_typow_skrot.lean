----------------------------------------------------------------------------------------------------
-- Skrypt służący do powtarzania treści omówionych w "Krótkim wprowadzeniu do teorii typów".

/-
Prostsza wersja teorii typów do uczenia się przez formalne wyprowadzanie i omawianie osądów:
Stosując reguły składniowe wyprowadzania osądów w teorii typów, możemy skonstruować między innymi
uogólnioną identyczność. Akurat tutaj używam zmodyfikowanej przeze mnie w celach dydaktycznych
wersji teorii typów o nazwie `λD` (~ "rachunek λ z Definicjami"), którą zaproponowali Geuvers i
Nederpelt. W rachunku `λD` hierarchia typów jest skończona, bo składa się tylko z dwóch tak zwanych
sortów: wszystkie zwykłe typy mają tam typ `*`, a `*` jest jedynym termem typu `□`, na którym kończy
się hierarchia typów. Ponieważ rachunek `λD` jest znacznie prostszy niż wersja teorii typów, której
używa Lean, `λD` nadaje się moim zdaniem lepiej do ręcznego powtarzania.

Jak warto to powtarzać?: Próbując wyprowadzić w takim sam sposób te same osądy z pamięci pisząc na
kartce. W sytuacji utknięcia lub wątpliwości należy wrócić do tego skryptu i spróbować znowu, aż do
skutku. W ten sposób mechanika działania teorii typów będzie stopniowo wchodzić w krew (αἷμα).

Najpierw omówię szczegółowo wszystkie kroki wyprowadzania definicji stałej `uid` oznaczającej
uogólnioną identyczność i redukcji aplikacji tej stałej do termów `Nat` i `3`, a potem zapiszę te
wszystkie kroki bez komentarzy, żeby ułatwić Ci ich samodzielne czytanie.

Wszystkie derywacje `λD` zaczynają się od zastosowania reguły `sort`, która pozwala zapisać
następujący osąd:

(1) `[] ⊢ * : □`

Można powiedzieć, że w `λD` symbol `*` jest po to, żeby wszystkie przyziemne typy miały jakiś typ, a
symbol `□` jest po to, żeby sam początek miał również strukturę osądu.

Ponieważ w `λD` term `*` jest "meta"-typem wszystkich zwykłych typów, a symbol `typ` nie występuje w
kontekście (1), możemy zastosować do (1) regułę wprowadzania zmiennej o typie `*`, a zatem
oznaczającej (zwykły) typ, i o jeszcze nie zajętej nazwie `typ`:

(2) `[typ : *] ⊢ typ : *`

-wprowadzenie zmiennej względem (2)->

(3) `[typ : *, term : typ] ⊢ term : typ`

Abstrahowanie polega na przeniesieniu ostatniego elementu kontekstu — `A : B` — na prawą stronę
symbolu derywacji, jako nagłówek funkcji anonimowej otaczającej wyjściowy term ...

`(fun (A : B) => <term wyjściowy>) ...`

... i na odpowiadającej temu przekształceniu zmianie typu osądzanego termu:

`... : B → <typ wyjściowy>`.

-abstrahowanie (3)->

(4) `[typ : *] ⊢ (fun (term : typ) => term) : typ → typ`

-abstrahowanie (4)->

(5) `[] ⊢ (fun (typ : *) => (fun (term : typ) => term)) : (typ : *) → (typ → typ)`

Wyprowadzalność wymienialnych (ponieważ abstrahowanie jest odwracalne) osądów (3) - (5) pozwala
wprowadzić definicję (którą poznajemy po symbolu definiowania `:=`) na trzy sposoby, na przykład
stosując wygodną i względnie czytelną, chociaż nie pozbawioną redundancji konwencję, zgodnie z którą
wszystkie parametry definiowanej funkcji zapisujemy w kontekście i podajemy je ponownie jako (już
nie typowane) argumenty aplikacji tej funkcji ...

(6') `[typ : *, term : typ] ⊢ uid typ term := term : typ`

... ale ponieważ używamy tej stałej jako nazwy funkcji, to bliższa praktyce (choć może mniej
czytelna) jest taka konwencja zapisywania definicji funkcji (ostatnia para nawiasów w typie jest
opcjonalna, ponieważ w teorii typów strzałka wiążę z prawej):

(6) `[] ⊢ uid := (fun (typ : *) => (fun (term : typ) => term)) : (typ : *) → typ → typ`

Od tego momentu (w tekście) `uid` jest częścią *środowiska* (stałych zdefiniowanych). Możemy teraz
użyć tej stałej zgodnie z jej typem, nie podając jej w kontekście, i używać jej jak każdej innej
funkcji (zakładam tu, że `Nat` jest wcześniej zdefiniowaną stałą, oznaczającą jakiś typ):

(7) `[] ⊢ uid Nat : Nat → Nat`

Widzimy, że w ramach aplikacji (7) zachodzi automatycznie przekształcenie polegające na podstawianiu
za zmienną na poziomie typu. W ten sposób w teorii typów działają typy zależne. Ponieważ aplikacja
`uid Nat` jest funkcją z typu `Nat`, możemy aplikować term złożony `uid Nat` do termów typu `Nat` (a
tu zakładam, że `3` jest z definicji termem typu `Nat`):
]\
'
(8') `[] ⊢ (uid Nat) 3 : Nat`

Ponieważ aplikacja wiąże z lewej, nawiasy w (8') są opcjonalne:

(8) `[] ⊢ uid Nat 3 : Nat`

W (8) mamy dwie redukowalne aplikacje. Redukcja aplikacji nie wpływa na typ otaczającego termu i
polega na odrzuceniu nagłówka funkcji i podstawieniu argumentu w ciele funkcji w miejscu każdego
wystąpienia zmiennej będącej nazwą parametru:

(9) `[] ⊢ (fun (term : Nat) => term) 3 : Nat`

Została ostatnia aplikacja do zredukowania:

(10) `[] ⊢ 3 : Nat`

To koniec redukcji, ponieważ nie ma tu aplikacji.

W Leanie najprościej jest zdefiniować tą samą funkcję umieszczając wszystkie zmienne w kontekście,
czyli przed głównym dwukropkiem, i korzystając z tego, że typ rezultatu jest wymuszony przez ciało
definicji, a więc nie trzeba go podawać, a wobec tego nie trzeba też zapisywać głównego dwukropka:
-/

def uid (typ : Type) (term : typ) := term

#check uid Nat   -- `uid Nat : Nat → Nat`

#check uid Nat 3 -- `uid Nat 3 : Nat`

-- Ewaluacja ostatniego termu polega na rozwinięciu definicji `uid` i redukcji dwóch aplikacji:

#check (fun (typ : Type) => (fun (term : typ) => term)) Nat 3 -- `... : Nat`

#check (fun (term : Nat) => term) 3                           -- `... : Nat`

#check 3                                                      -- `... : Nat`

-- Currying: W ten sposób funkcje jednoargumentowe mogą udawać funkcje wieloargumentowe.

----------------------------------------------------------------------------------------------------
-- DERYWACJA DO POWTARZANIA PRZEZ ODTWARZENIE Z PAMIĘCI NA KARTCE I OMAWIANIE WSZYSTKICH KROKÓW,
-- ZAPISANA Z NAZWAMI UŻYTYCH REGUŁ

/-
(1)  `[] ⊢ * : □`                                                                             (sort)

(2)  `[typ : *] ⊢ typ : *`                                                                 (var) (1)

(3)  `[typ : *, term : typ] ⊢ term : typ`                                                  (var) (2)

(4)  `[typ : *] ⊢ fun (term : typ) => term : typ → typ`                                  (abstr) (3)

(5)  `[] ⊢ fun (typ : *) => (fun (term : typ) => term) : (typ : *) → typ → typ`          (abstr) (4)

(6)  `[] ⊢ uid := fun (typ : *) => (fun (term : typ) => term) : (typ : *) → typ → typ`     (def) (5)

(7)  `[] ⊢ uid Nat : Nat → Nat`                                                     (appl) (6) i ...

(8)  `[] ⊢ uid Nat 3 : Nat`                                                         (appl) (7) i ...

(9)  `[] ⊢ (fun (typ : *) => (fun (term : typ) => term)) Nat 3 : Nat`                    (δ-red) (6)

(10) `[] ⊢ (fun (term : Nat) => term) 3 : Nat`                                           (β-red) (9)

(11) `[] ⊢ 3 : Nat`                                                                     (β-red) (10)

Legenda: (var) to nazwa reguły wprowadzania zmiennej, (abstr) to nazwa reguły abstrahowania, czyli
tworzenia funkcji anonimowej, inaczej λ-abstrakcji, (def) to nazwa reguły definiowania nowej stałej,
(appl) to nazwa reguły aplikacji (funkcji do termu o typie jej parametru), (δ-red) to tak zwana
δ-redukcja, czyli rozwijanie definicji (jakiejś stałej), a (β-red) to tak zwana β-redukcja, czyli
redukcja aplikacji funkcji do argumentu przez podstawienie argumentu w miejsca wystąpień w jej ciele
zmiennej będącej jej parametrem. Wielokropek pojawia się zamiast indeksów osądów, o których tutaj
zakładamy, że zostały już wcześniej wyprowadzone: w kroku (7) chodzi o definicję stałej `Nat : *`, a
w kroku (8) o definicję stałej `3 : Nat`.
-/
