# Étude préparatoire 128 — T14, composition et existence à rapport imposé

Statut : proposition scientifique, non implantée. Orientation VI achevée en 127b d'après le journal communiqué (156 modules, 1545 noms audités, axiomes usuels, zéro avertissement projet). La confirmation documentaire dans ~/Theorie sera intégrée à la première livraison scientifique suivant l'accord de l'utilisateur. Aucune modification Lean ni de l'environnement dans cette étude. L'état 127b a été reconstitué par rejeu des payloads des scripts 122–127b avec contrôle des empreintes anciennes et nouvelles de chaque fichier remplacé.

## 1. Énoncés et conventions

Pour W,H>0, les propositions suivantes seront à établir équivalentes : (a) W/H est rationnel ; (b) il existe un pavage de W×H ; (c) il existe un pavage parfait non trivial de W×H ; (d) pour tout ensemble fini F de réels positifs, il existe un pavage parfait non trivial de W×H dont aucune taille n'appartient à F ; (e) il existe une suite de pavages parfaits non triviaux de W×H dont les ensembles de tailles sont deux à deux disjoints. Les ordres des pavages peuvent varier. « Non trivial » signifie 1<n ; IsPerfect seul autorise n=1. Aucune prétention de simplicité ou d'ordre minimal à rapport imposé.

(b) implique (a) par Tiling.normalized_rational, déjà acquis. (e) implique (d) car chaque taille interdite rencontre au plus un membre de la suite. Réciproquement, (d) implique (e) par choix récursif évitant l'union finie des tailles antérieures. (d) implique (c), qui implique (b). Le noyau constructif restant est (a) implique (d).

## 2. Littérature réellement examinée

B02 : Brooks, Smith, Stone, Tutte, The Dissection of Rectangles into Squares, Duke Math. J. 7 (1940), 312–340. DOI https://doi.org/10.1215/S0012-7094-40-00718-9 ; copie https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf . Images des pages 330–338 consultées, en particulier §§8.1–8.2, (9.21)–(9.26), figures 12–13, (9.31)–(9.45). Le théorème (9.45) passe de (9.44) à une grille de carrés égaux. §8.4 concerne des polygones et des pavages simples : non nécessaire ici. Les formules historiques doivent être contrôlées directement (signes, orientations, égalités). Les arguments ci-après sont une adaptation géométrique et algébrique proposée, pas une transcription littérale.

B23 : Sprague, exemple de 1939, Math. Z. 45, 607–608 ; les deux pages de la traduction anglaise https://djm.cc/sprague.pdf ont été relues sous forme d'images. Construction de Stöhr, deux pavages de rectangles de même forme et séparation par divisibilité, carré parfait à 55 pièces. L'article de Sprague de 1940, J. reine angew. Math. 182, 60–64 (DOI 10.1515/crll.1940.182.60) est repéré mais sa preuve n'a pas été obtenue. On ne lui attribue pas ici un argument non lu.

## 3. Infrastructure générale de composition

Conserver Square et Tiling. Pour un pavage T de n pièces et, pour chaque i, un pavage S_i du carré unité de m_i pièces, remplacer la pièce i par l'image de S_i sous l'homothétie de rapport s_i=(T.tile i).side et la translation par son coin inférieur gauche. Les indices naturels sont Sigma i : Fin n, Fin (m_i), puis Fintype.equivFin pour retrouver Fin (∑ i,m_i). L'ordre est la somme des ordres. La couverture se déduit des deux couvertures, les intérieurs sont disjoints dans une même pièce mère par homothétie, dans deux pièces mères différentes par inclusion des intérieurs. L'inclusion stricte des intérieurs résulte des bornes des pièces dans le carré mère. La perfection équivaut à celle de chaque S_i et à la disjonction deux à deux des ensembles de tailles après mise à l'échelle s_i. Le pavage mère n'a pas besoin d'être parfait.

Généraliser ce principe à une famille finie auxiliaire de rectangles axiaux positifs, recouvrant un rectangle avec intérieurs disjoints, chaque rectangle étant muni d'un Tiling de ses dimensions. Ce certificat peut être une hypothèse/structure auxiliaire locale et non une refonte de Tiling. Les indices Sigma et le critère semi-ouvert sont réutilisables. Le certificat géométrique de 122b Tiling.ofHalfOpen permet d'utiliser des partitions exactes, notamment par bandes. Il faut établir le sens utile fermé → semi-ouvert si on l'emploie pour des pavages quelconques ; sinon, composer directement les couvertures fermées.

Si le carré unité satisfait (d), tout rectangle de rapport rationnel le satisfait : écrire W=mc, H=kc avec m,k entiers positifs et c>0. La grille de mk cellules de côté c est un pavage. Choisir successivement pour chaque cellule un pavage unitaire évitant F/c et l'union des tailles normalisées déjà choisies. Toutes les cellules sont remplacées ; la perfection globale ne repose pas sur celle de la grille initiale. Comme chaque pavage unitaire a au moins deux pièces, le résultat est non trivial. On peut en outre borner la taille maximale par n'importe quel epsilon>0 en subdivisant le carré unité en une grille suffisamment fine (conséquence facultative, sans nouvelle construction de base).

## 4. Famille auxiliaire de rectangles parfaits (B02 §9.2)

Définir en entiers φ_0=0, φ_1=1, φ_{r+1}=4φ_r−φ_{r−1}. Pour r≥1, φ_r>0, φ_{r+1}≥3φ_r, les φ_r croissent strictement et les différences successives également ; φ_r et φ_{r−1} sont premiers entre eux par l'algorithme d'Euclide. La parité alterne. Fixer n≥3 ; noter A=φ_n, B=φ_{n−1} et q=5A+B.

Pour 1≤r≤n, poser b_r=(q−3(φ_r−φ_{r−1}))/2 ; poser b_{n+1}=2A+B. Pour 1≤r<n, a_r=q−b_r, c_r=3φ_r. Poser a_{n+1}=3A et d=A−B. Il n'y a pas de pièce a_n. La formule de b_r est obtenue en imposant a_r+b_r=q et b_r−b_{r+1}=3φ_r : retenir ces égalités plutôt que recopier un signe ambigu de (9.22). Ces tailles sont entières par alternance de parité. Les égalités utiles sont :

- b_r−b_{r+1}=c_r (r<n) ; b_{n+1}−b_n=d ;
- a_r=b_r+c_r−c_{r−1} (r<n, c_0=0) ; b_n=c_{n−1}+d ; a_{n+1}=b_{n+1}+d.
- 0<c_1<…<c_{n−2}<d<c_{n−1}<b_n<b_{n+1}<b_{n−1}<…<b_1<a_1<…<a_{n−1}<a_{n+1}<q.

Justification des inégalités non immédiates : écrire A=4B−C avec C=φ_{n−2}>0 et B≥3C. Alors d=3B−C, b_n=6B−C, b_{n+1}=9B−2C, b_{n−1}=9B−C, a_{n−1}=12B−4C, a_{n+1}=12B−3C. Les différences φ_r−φ_{r−1} sont strictement croissantes ; b_1=(q−3)/2 et a_1=(q+3)/2. Ainsi tous les côtés sont positifs et distincts, et inférieurs à q.

Construction directe des coordonnées (évite d'introduire une carte planaire indexée par n) : définir L_0=0, L_r=∑_{j=1}^r b_j. Les n+1 carrés du bas ont coin (L_{r−1},0) et côté b_r. Pour r<n placer un carré de côté c_r en (L_r,b_{r+1}) et un carré de côté a_r en (L_{r−1}+c_{r−1},b_r). Placer le carré de côté d en (L_n−d,b_n), et celui de côté a_{n+1} en (L_n−d,b_{n+1}). La vérification se fait colonne par colonne : pour r<n, le bloc [L_{r−1},L_r) se partage en une partie gauche de largeur c_{r−1}, couverte au-dessus de b_r par le raccord précédent puis le carré supérieur précédent (partie vide pour r=1), et le reste par a_r. Dans le bloc n, c_{n−1} et d partagent exactement la largeur b_n ; les carrés supérieurs correspondants sont a_{n−1} et a_{n+1}. Dans le dernier bloc, a_{n+1} couvre tout au-dessus de b_{n+1}. On utilise c_{r−1}≤b_r, conséquence de la chaîne. Les intervalles semi-ouverts assurent l'unicité sur les frontières. Les carrés supérieurs atteignent la hauteur q. C'est un pavage parfait d'ordre 3n+1 (n+1 du bas, n du haut, n raccords).

Largeur p=L_{n+1} : sommation télescopique donne 2p=(5n+1)A+(n+2)B. Donc (n+2)q−2p=9A et 10p−(5n+1)q=9B, d'où gcd(p,q) divise 9. Aussi 2p=nq+A+2B, donc p/q>n/2. Ce sont les propriétés nécessaires au motif suivant ; aucune formule fermée avec sqrt(3) n'est indispensable.

## 5. Motif fini du carré paramétré (adaptation B02 §§8.2 et 9.3)

Soit t=p/q>180. Construire deux rectangulations de largeur L=16t²+30t+11 et hauteur K=5t²+26t+24. Les niveaux de l'assemblage gauche sont haut K, bas 0, A3=3t²+17t+20, B1=3t²+13t+11, B2=5t²+17t+16, B3=13t+17. Ceux de droite sont haut K, bas 0, A3 identique, B1=11t+16, B2=3t²+18t+17, B3=5t²+14t+11. Les coefficients ont été recalculés à partir des deux graphes de la figure 13 par résolution symbolique exacte des équations linéaires ; il reste à certifier le motif dans Lean. Chaque arête représente un rectangle de hauteur différence positive des niveaux et de largeur égale à cette hauteur (arête unitaire) ou à t fois cette hauteur (arête pondérée). On n'a besoin que de ces deux motifs finis, pas d'une théorie générale des réseaux pondérés.

### Preuve géométrique par balayage descendant

La notation XY désigne le rectangle entre niveaux X et Y, haut A1 et bas A2. Au sommet, les rectangles de gauche à droite sont A1B3, A1B2, A1A3 (ce dernier est le carré commun E=2t²+9t+4). Descendre aux niveaux intermédiaires ; remplacer un bloc contigu de rectangles qui s'achèvent à ce niveau par un bloc de même largeur, en conservant l'ordre horizontal des autres rectangles. Les séquences ci-dessous fixent toutes les abscisses par sommes de largeurs. Les rectangles marqués * ont largeur t fois leur hauteur, les autres sont des carrés. Pour t>180, toutes les hauteurs sont strictement positives.

Gauche : niveaux B2>A3>B1>B3.
- Au départ : A1B3, A1B2*, A1A3.
- B2 : remplacer A1B2* par B2B3, B2B1, B2A3.
- A3 : remplacer B2A3, A1A3 par A3B1*.
- B1 : remplacer B2B1, A3B1* par B1B3, B1A2.
- B3 : remplacer A1B3, B2B3, B1B3 par B3A2*.
- À A2 ne restent que B3A2*, B1A2 ; leur somme est L.

Droite : niveaux B3>B2>A3>B1.
- Au départ : A1B3*, A1B2, A1A3.
- B3 : remplacer A1B3* par B3A2, B3B1, B3B2.
- B2 : remplacer B3B2, A1B2 par B2B1, B2A3*.
- A3 : remplacer B2A3*, A1A3 par A3B1.
- B1 : remplacer B3B1, B2B1, A3B1 par B1A2*.
- À A2 ne restent que B3A2, B1A2*.

À chaque transition, les égalités de largeurs se vérifient par développement polynomial. Chaque tranche horizontale est donc partitionnée. Il s'agit d'une preuve géométrique à formaliser, non d'une hypothèse de plongement. Un motif de ce type est réutilisable comme certificat général de balayage, si cela ne surcharge pas l'implantation.

Les deux rectangulations ont le carré E au coin supérieur droit. Après rotation de la seconde (ou transposition et réflexion convenables), placer la première dans [0,L]×[0,K] et la seconde de dimensions K×L dans [L−E,L−E+K]×[K−E,K−E+L], avec son carré E au coin inférieur gauche. Leur intersection est exactement ce carré. Ne conserver E qu'une fois. Deux carrés supplémentaires, de côtés L−E et K−E, complètent le carré extérieur de côté D=L+K−E=19t²+47t+31. L'un est en haut à gauche, l'autre en bas à droite. Les bornes E<L,K sont immédiates pour t>180. Les six rectangles de rapport t (éventuellement transposés) seront subdivisés par des copies mises à l'échelle du pavage p×q de §4.

### Tailles après multiplication par q²

Quinze carrés fixes sont de côté f_i(p,q)=a_i p²+b_i pq+c_i q², coefficients de (9.32) :
(14,21,7), (5,14,11), (5,13,7), (5,4,−1), (5,3,−5), (3,17,20), (3,13,11), (3,7,1), (3,6,4), (3,0,−6), (2,9,4), (2,8,7), (2,4,5), (2,0,−4), (2,−4,−6).
Les six multiplicateurs des pavages insérés sont αp+βq avec (α,β) dans [(13,17),(12,13),(11,16),(9,8),(4,9),(1,−3)]. Le côté extérieur est 19p²+47pq+31q². Si les côtés du pavage inséré sont ξ, les côtés nouveaux sont ξ(αp+βq). Le nombre de pièces est 15+6(3n+1), mais ne pas confondre cette famille avec la classification de tous les ordres à rapport fixé.

## 6. Perfection et évitement fini

Perfection interne (B02 9.31) : pour t>180, les quinze polynômes fixes sont positifs, distincts dans l'ordre de la liste (comparaison des coefficients et bornes élémentaires). Leur minimum 2p²−4pq−6q² est supérieur à (13p+17q)q, maximum possible des tailles insérées. À multiplicateur égal, les tailles insérées sont distinctes par perfection de R_n. Si deux multiplicateurs différents donnent une taille égale, alors p(αξ−γη)=q(δη−βξ), avec 0<ξ,η<q entiers. Le déterminant αδ−βγ est non nul pour chaque paire des six coefficients. Donc δη−βξ≠0, et sa valeur absolue est <20q (coefficients β,δ entre −3 et 17). Puis p/gcd(p,q) divise ce nombre, impliquant p<180q puisque gcd(p,q)≤9 : contradiction. Cette preuve ne demande aucune approximation numérique.

Évitement fini : adaptation plus courte de (9.39)–(9.44). Après normalisation par le côté extérieur, une taille insérée est ≤(13t+17)/(19t²+47t+31), qui tend vers zéro lorsque t→+∞. Pour éviter F fini de tailles positives, prendre t assez grand que cette borne soit inférieure au minimum de F (cas F vide immédiat).

Les tailles fixes normalisées ont la forme f_i(t,1)/D(t). Pour chaque r∈F, l'égalité f_i(t,1)=rD(t) est une équation polynomiale de degré au plus 2, dont le polynôme est non nul. En effet, si les coefficients étaient proportionnels, 19b_i=47a_i ; puisque 19 et 47 sont premiers entre eux et 0<a_i<19, c'est impossible. Ce raisonnement vaut pour r réel, pas seulement rationnel. Ainsi il n'existe qu'un ensemble fini de valeurs de t interdites par les tailles fixes. Comme les t_n=p_n/q_n→+∞, choisir n suffisamment grand évite simultanément les deux types de tailles et assure la perfection. Il n'est pas nécessaire que t_n soit injective ni de comparer deux membres de la famille à la fois. On obtient directement (d) pour le carré unité, puis pour tout rectangle commensurable par §3.

## 7. Lean et périmètre proposé

Interfaces relues dans l'état reconstitué : Pavages/Basic.lean (Square, Tiling, IsPerfect, tile_subset, order_pos), Scaling.lean (Square.scale, Tiling.scale, scale_isPerfect_iff), Reindex.lean, OrderSpectrum.lean (Square.rebase, Tiling.adjoinRight et extraction), Rational.lean (Tiling.normalized_rational), HalfOpenCertificate.lean (Tiling.ofHalfOpen), Example112x112.lean. Le carré 112×112 est un exemple validé, pas la preuve de la famille infinie. Pas de modification nécessaire des types fondamentaux. Dans Mathlib au commit verrouillé 0df444a360eaa60ab8c11dca51a86af692955474, les sources publiques Data/Fintype/Sigma.lean (Sigma.instFintype et unions finies) et Algebra/Polynomial/Roots.lean (finite_setOfPred_isRoot, card_roots', exists_max_root) ont été consultées ; leurs signatures locales restent à vérifier si nécessaire. Pour la croissance, on peut éviter une dépendance aux limites analytiques par des bornes explicites et l'archimédianité.

Organisation proposée : (VII.1) substitutions et certificats rectangulaires, grilles et conséquences conditionnelles de l'évitement ; (VII.2) récurrence entière et famille de rectangles larges ; (VII.3) motif paramétré fini, perfection et évitement fini ; (VII.4) théorème T14, suite disjointe, conséquences directes. Regrouper les modules par dépendances et contenu mathématique, viser l'accord 116 sans quota artificiel. Nettoyage groupé des avertissements au terme de l'orientation selon 125. Ne pas engager la simplicité à rapport imposé, les réseaux pondérés généraux, une classification ou les évolutions méthodologiques. Validation conceptuelle soumise ; preuve mathématique préparatoire à relire lors de l'implantation ; validation formelle non commencée. Lean indisponible dans l'environnement de rédaction.


## Accord et mise en œuvre
Orientation VII approuvée directement par l’utilisateur après la proposition 128. Voir ETUDE-129 pour la première livraison candidate ; 127b validé sans avertissement propre au projet.
