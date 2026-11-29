# Übersicht: Lean-Formalisierung zu up2p und up3p

## 1. Stand

| Aussage | Lean-Name | Stand |
|---|---|---|
| Monotonie entlang von Pfaden | `step`, `mono` | ausgeschrieben |
| Gleiche Richtung, gleiches Ziel | `same_dir` | ausgeschrieben |
| Transitive Kante ist diagonal | `transitive_is_diag` | ausgeschrieben |
| Zwei Steigungen: keine transitive Kante | `no_transitive_two` | ausgeschrieben |
| Pfade können eine diagonale Kante nicht umgehen | `cannot_cross` | ausgeschrieben |
| Typ-1-Hindernis an der Quelle | `no_type1` | ausgeschrieben |
| Einschränkung auf Teilgraphen | `comap` | ausgeschrieben |
| up2p notwendig: keine transitive Kante | `necessary_noTransitive` | ausgeschrieben |
| Konstruktion: Kanten korrekt und in der Box | `segs_ok` | ausgeschrieben |
| Satz up2p vollständig | `up2p_iff` | **offen** (Gradschranke, Rückrichtung) |
| Satz up3p vollständig | `up3p_iff` | **offen** |

Nicht formalisiert sind außerdem die Varianten mit gegebener Einbettung,
Typ-2-Kanten, die Senkenseite bei Typ 1 und die Planarität der Konstruktion.

## 2. Modell

"Oben" ist Nordost. Erlaubte Kantenrichtungen:

- zwei Steigungen: horizontal (1,0), vertikal (0,1)
- drei Steigungen: zusätzlich diagonal (1,1)

Eine **Zeichnung** ordnet jedem Knoten einen Punkt $p$ zu, sodass gilt:

1. $p$ ist injektiv.
2. Jede Kante $a \to b$ zeigt in eine erlaubte Richtung (positives Vielfaches).
3. Kein Knoten liegt im Inneren einer Kante.
4. Zwei verschiedene Kanten schneiden sich höchstens in gemeinsamen Endknoten.

Notation: $a \leadsto b$ bedeutet, dass es einen gerichteten Pfad von $a$ nach
$b$ gibt (auch der Länge 0). Außerdem sei $h(q) = q_x + q_y$.

## 3. Grundlemmata

### 3.1 Monotonie
**Aussage.** Für jede Kante $a \to b$ gilt $x(a) \le x(b)$, $y(a) \le y(b)$ und
$h(a) < h(b)$. Die ersten beiden Ungleichungen gelten auch für $a \leadsto b$.

**Beweis.** Jede erlaubte Richtung hat nichtnegative Komponenten, und mindestens
eine ist positiv. Für Pfade folgt die Aussage per Induktion. ∎

### 3.2 Gleiche Richtung, gleiches Ziel
**Aussage.** Zeigen $u \to a$ und $u \to b$ in dieselbe Richtung, so ist $a = b$.

**Beweis.** Sei o. B. d. A. die Kante nach $a$ höchstens so lang wie die nach $b$.
Dann liegt $p(a)$ auf der Strecke $u b$. Nach Bedingung 3 ist $a = u$ oder
$a = b$. Wegen $h(u) < h(a)$ ist $a \ne u$, also $a = b$. ∎

### 3.3 Eine transitive Kante ist diagonal
**Aussage.** Gelte $u \to v$, $u \to w$, $w \leadsto v$ und $w \ne v$.
Dann ist $u \to v$ diagonal.

**Beweis.** Angenommen, $u \to v$ ist horizontal, also $y(v) = y(u)$. Ist
$u \to w$ ebenfalls horizontal, folgt $w = v$ nach 3.2. Andernfalls ist
$y(w) > y(u) = y(v)$, im Widerspruch zu $w \leadsto v$ und 3.1. Der vertikale
Fall geht analog mit vertauschten Koordinaten. ∎

### 3.4 Folgerung für zwei Steigungen
Ohne diagonale Richtung kann es nach 3.3 keine transitive Kante geben. ∎

## 4. Typ-1-Hindernis

Für eine diagonale Kante $u \to v$ sei $f(q) = (q_x - u_x) - (q_y - u_y)$.
Auf der Geraden durch die Kante ist $f = 0$, auf den beiden Seiten hat $f$
verschiedene Vorzeichen.

### 4.1 Kein Seitenwechsel
**Aussage.** Sei $u \to v$ diagonal, $u \leadsto w \leadsto m \leadsto v$,
$m \ne v$ und $h(w) > h(u)$. Dann liegen $w$ und $m$ nicht auf verschiedenen
Seiten der Geraden.

**Beweis.** Angenommen doch. Auf dem Pfad von $w$ nach $m$ gibt es eine erste
Kante $c \to d$, bei der $c$ noch auf der Seite von $w$ liegt und $d$ nicht mehr.
Nach dem Zwischenwertsatz gibt es einen Punkt $q$ auf der Strecke $cd$ mit
$f(q) = 0$. Wegen 3.1 gilt $x(u) \le x(c) \le q_x \le x(d) \le x(v)$. Also liegt
$q$ auch auf der Strecke $uv$.

Es ist $c \ne u$, denn $h(c) > h(u)$. Wegen Bedingung 4 ist $q$ daher ein
gemeinsamer Endknoten von $cd$ und $uv$:

- $q = u$: $c = u$ ist ausgeschlossen, und $d = u$ widerspricht
  $h(d) > h(c) > h(u)$.
- $q = v$ mit $c = v$: Das widerspricht $h(c) < h(d) \le h(v)$.
- $q = v$ mit $d = v$: Aus $v = d \leadsto m \leadsto v$ folgt mit 3.1
  $p(m) = p(v)$, also $m = v$. Widerspruch. ∎

### 4.2 Das Hindernis
**Aussage.** Seien $a, b, v$ drei verschiedene Nachfolger von $u$. Es gelte
$a \leadsto m$, $b \leadsto m$, $m \leadsto v$ und $m \ne v$. Dann gibt es keine
up3p-Zeichnung.

**Beweis.** Wegen $a \leadsto v$ ist $u \to v$ nach 3.3 diagonal. Nach 3.2 sind
dann $u \to a$ und $u \to b$ nicht diagonal und haben verschiedene Richtungen.
Sei o. B. d. A. $u \to a$ horizontal und $u \to b$ vertikal. Dann ist
$f(a) > 0$ und $f(b) < 0$.

- $f(m) < 0$: Der Pfad $a \leadsto m$ wechselt die Seite, Widerspruch zu 4.1.
- $f(m) > 0$: Der Pfad $b \leadsto m$ wechselt die Seite, Widerspruch zu 4.1.
- $f(m) = 0$: Wegen $u \leadsto m \leadsto v$ liegt $m$ auf der Strecke $uv$,
  also ist $m \in \{u, v\}$. Nun ist $m \ne v$ vorausgesetzt, und $m = u$
  widerspricht $a \leadsto m$ und $h(a) > h(u)$. ∎

## 5. up2p: keine transitive Kante ist notwendig

### 5.1 Definitionen
Ein SP-Graph ist eine einzelne Kante, eine Serienkomposition oder eine
Parallelkomposition. "Simple" bedeutet: Nie haben beide Teile einer
Parallelkomposition eine direkte s-t-Kante.

"NoTransitive" bedeutet: Kein Teil einer Parallelkomposition hat eine direkte
s-t-Kante. Dass dies für den ganzen Graphen "keine transitive Kante"
entspricht, ist in Lean **nicht bewiesen**.

### 5.2 Hilfslemma
**Aussage.** Jeder SP-Graph hat eine Kante $s \to w$ mit $w \leadsto t$. Gibt es
keine Kante $s \to t$, so kann man $w \ne t$ wählen.

**Beweis.** Induktion. Bei einer Kante ist $w = t$. Bei einer Serienkomposition
nimmt man die erste Kante des unteren Teils und verlängert den Pfad durch den
oberen. Bei einer Parallelkomposition nimmt man die Kante aus einem der Teile. ∎

### 5.3 Satz
**Aussage.** Ist ein einfacher SP-Graph up2p-zeichenbar, so gilt "NoTransitive".

**Beweis.** Induktion über den Aufbau. Jede Zeichnung des Graphen liefert durch
Einschränkung Zeichnungen beider Teile, daher greift die Induktionsvoraussetzung.
Zu zeigen bleibt für eine Parallelkomposition von $A$ und $B$, dass keiner der
Teile eine s-t-Kante hat. Angenommen, $A$ hat eine. Wegen "Simple" hat $B$ keine.
Nach 5.2 gibt es in $B$ eine Kante $s \to w$ mit $w \leadsto t$ und $w \ne t$.
Damit ist $s \to t$ transitiv, im Widerspruch zu 3.4. Für $B$ analog. ∎

## 6. up2p: Teile der Konstruktion

Rekursive Definition von Breite $W$ und Höhe $H$:

| Baustein | $W$ | $H$ |
|---|---|---|
| Punkt | 0 | 0 |
| Kante | 1 | 0 |
| Serie(A, B) | $W_A + W_B$ | $H_A + H_B$ |
| Parallel(M, N) | $W_M + W_N + 1$ | $H_M + H_N + 1$ |

- **Serie:** $B$ wird um $(W_A, H_A)$ verschoben.
- **Parallel:** $M$ wird um $(W_N + 1, 0)$ verschoben, $N$ um $(0, H_M + 1)$.
  Dazu kommen vier Verbindungskanten:
  - $(0,0) \to (W_N+1, 0)$
  - $(0,0) \to (0, H_M+1)$
  - $(W_N+1+W_M, H_M) \to (W, H)$
  - $(W_N, H_M+1+H_N) \to (W, H)$

**Aussage.** Jede erzeugte Strecke ist horizontal oder vertikal, zeigt nach
rechts bzw. oben und hat ihre Endpunkte in $[0,W] \times [0,H]$.

**Beweis.** Induktion. Für die Kante ist das klar. Verschiebungen erhalten die
Richtung, und die verschobenen Teilboxen liegen in der neuen Box. Die vier
Verbindungskanten prüft man anhand der Koordinaten. ∎

**Noch offen:** Kreuzungsfreiheit, Injektivität der Knoten und der Nachweis, dass
die Strecken genau den gegebenen SP-Graphen darstellen.

## 7. Nächste Schritte
1. Code kompilieren und Fehler beheben.
2. Gradschranken beweisen (folgt aus 3.2).
3. Planarität der up2p-Konstruktion und Anbindung an den SP-Baum.
4. Typ 1 an der Senke (Spiegelung) und Anbindung an den Baum.
5. Konstruktion für drei Steigungen mit expliziten Invarianten.
