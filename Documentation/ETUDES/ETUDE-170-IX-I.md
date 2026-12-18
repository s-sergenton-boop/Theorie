# IX.I — étude préparatoire soumise à approbation (lot documentaire 170)

Aucun énoncé Lean nouveau, aucune compilation. Référence : commit scientifique
99b5fdcba2a97176b92e68c3793951311443864e. Les quatre étapes du programme
approuvé restent dans leur ordre. Les énoncés suivants sont des objectifs
mathématiques, pas des résultats certifiés.

## Sources et acquisition

B02 (Brooks–Smith–Stone–Tutte, 1940), [article original](https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf) :
§1.1, §2.2 (2.21–2.26), §2.3 (2.32–2.37), §3.3, §§4.2, 5.1–5.2,
§6 (6.11–6.21). Fac-similé et OCR ciblés, dont images pp. 325–327 :
ne pas transcrire automatiquement les exposants et signes OCR.
J. Sherman et W. J. Morrison, *Adjustment of an inverse matrix corresponding
to a change in one element of a given matrix*, Ann. Math. Statist. 21 (1950),
124–127 ; M. A. Woodbury, *Inverting modified matrices*, Memorandum Report 42,
Princeton (1950). Notices bibliographiques consultées, originaux non obtenus
en texte intégral. Source de preuve complémentaire effectivement lue :
H. V. Henderson et S. R. Searle, *On deriving the inverse of a sum of matrices*,
SIAM Review 23 (1981), 53–60, [DOI](https://doi.org/10.1137/1023004),
[rapport Cornell 1980](https://ecommons.cornell.edu/bitstream/1813/32749/1/BU-647-M.pdf#page=1),
§§2–4 équations 8–17, 21–26 : dérivation, notamment sans inversibilité
du facteur central. Ne pas attribuer à 1950 une formule déjà présente sous
forme de transpedances dans B02 (1940).

Acquisition ciblée par GitHub en lecture seule : REPRISE, METHODOLOGIE,
BILAN-169, index, BIBLIOGRAPHIE, sources utiles dont ReducedLaplacian,
EffectiveResistance, PotentialDenominators, GroundedIntegerSystems,
GroupesCritiques/PolarLaplacianUpdate, PolarEdgeCompletion,
Interfaces/PrimitiveElectricalArithmetic. Ne pas considérer les fichiers
non ouverts comme lus. IX.E/G/H disposent déjà de la théorie des potentiels
et du déterminant réduit, du rang-un polaire, des arbres/forêts et du
quotient critique marqué, de la suppression-contraction et de la
spécialisation de Tutte. Conserver ces définitions.

Mathlib verrouillée 0df444a360eaa60ab8c11dca51a86af692955474 : sources
effectivement consultées via le connecteur GitHub dans
[Mathlib/LinearAlgebra/Matrix/SchurComplement.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean)
et [NonsingularInverse.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean).
Disponibles : Matrix.det_add_replicateCol_mul_replicateRow, det_add_mul,
det_one_add_mul_comm, det_fromBlocks₁₁, det_fromBlocks₂₂,
fromBlocks_eq_of_invertible₁₁, invOf_fromBlocks₁₁_eq,
mul_nonsing_inv, nonsing_inv_mul, transpose_nonsing_inv,
nonsing_inv_apply et isUnit_iff_isUnit_det.
Éviter de redémontrer complément de Schur/déterminant rang-un.
Pas de constat exhaustif d'absence de Sherman–Morrison/Woodbury dans
Mathlib ; recherche locale complémentaire avant nouvel auxiliaire général.
Aucun test Lean de signatures ; la révision source a été vérifiée.

## IX.I.1 — coefficients croisés

Réseau fini connexe unitaire G, arêtes indexées (parallèles, boucles
autorisées ici), sommets a,b,c,d, sol g. Incidence orientée fixée.
L_g laplacien réduit ; s_ab restriction de delta_a-delta_b au complément de g.
τ = nombre d'arbres = det L_g > 0. Rationalité par inverse sur Q, compatibilité
avec l'existant réel ; ne pas créer un deuxième potentiel indépendant.

- Z(ab,cd)=s_cd^T L_g^(-1) s_ab, coefficient de transfert par courant total 1.
- A(ab,cd)=τ Z(ab,cd)=s_cd^T adj(L_g) s_ab dans Z, transpedance de B02.
- Indépendance de g : deux solutions du même système de Kirchhoff complet
  diffèrent d'une constante, les différences de potentiel coïncident.
- Symétrie (réciprocité de Maxwell), antisymétrie dans chacun des deux
  couples, nullité si a=b ou c=d, composition par s_ab+s_bc=s_ac.
- Z(ab,ab)=R_eff(a,b) ; A(ab,ab)=F_ab, nombre de forêts enracinées
  séparant a,b, avec valeur nulle si a=b.
- 2Z(ab,cd)=R(a,d)+R(b,c)-R(a,c)-R(b,d) ; idem pour A avec F.
- Pour une arête e orientée u,v, Z(ab,uv) est le courant signé unitaire
  (conductance 1) ; A(ab,uv) le courant entier complet. Bien distinguer
  transfert entre paires, courant d'arête et futur courant pondéré.
- Forme symétrique positive sur les sources de somme nulle ; pas de
  non-dégénérescence sur le type des couples (redondances).

Preuves : inverse unique, transposition, adjugée, linéarité, identité de
polarisation ; cohérence avec Network.unitCurrentPotential,
groundedSource et les résistances existantes. GroundedSource spécialisé
au pôle de masse ne suffit pas à lui seul pour l'indépendance du sol.
Cible : API générale réutilisable en IX.J/K ; éviter une matrice de
transfert dépendante d'une numérotation des sommets.

## IX.I.2 — transformations

Pour une paire x=(u,v), s=s_uv, et modification L'=L+λss^T :
 λ=1 (adjonction), λ=-1 (suppression d'une arête existante), λ=n entier
(adjonctions parallèles) ; la formule abstraite sur un corps ne lance
pas encore les réseaux pondérés. Hypothèse 1+λZ(x,x) ≠ 0.

Sherman–Morrison :
 L'^(-1)=L^(-1)-λ L^(-1)s s^T L^(-1)/(1+λZ(x,x)).
 τ'=τ(1+λZ(x,x)).
 Z'(p,q)=Z(p,q)-λZ(p,x)Z(x,q)/(1+λZ(x,x)).
 A'(p,q)=A(p,q)+λ(A(p,q)A(x,x)-A(p,x)A(x,q))/τ.

Pour U,V rectangulaires compatibles et A inversible, Woodbury :
 (A+UV)^(-1)=A^(-1)-A^(-1)U(I+VA^(-1)U)^(-1)VA^(-1)
 quand I+VA^(-1)U est inversible. Vérifier par produit, utiliser
 det_add_mul et Schur déjà disponibles. Facteur central éventuellement
 singulier absorbé dans U ou V ; pas d'hypothèse inutile de son inversibilité.
 Connexité pour suppression ; le pont annule le dénominateur, ne pas
 appliquer l'inverse Lean totalisé à une matrice singulière.

Contracter une arête non boucle, ou identifier deux sommets distincts x :
 Z_C(p,q)=Z(p,q)-Z(p,x)Z(x,q)/Z(x,x),
 τ_C=τZ(x,x)=A(x,x),
 A_C(p,q)=(A(x,x)A(p,q)-A(p,x)A(x,q))/τ.
 p,q sont transportés par la projection du quotient ; p ou q peut devenir
 dégénéré. Preuve : potentiel corrigé pour imposer la même valeur aux
 extrémités, puis Kirchhoff sur quotient par somme des divergences.
 Déterminant par arbre/forêt et contraction déjà présents (pour paire
 non arête, adjoindre puis contracter une arête fraîche). Boucle : identité
 sous suppression, ne pas contracter par formule à dénominateur nul.
 Adjonction de pont pendant à nouveau sommet (B02 2.31) : considérer
 seulement comme résultat connexe si utile, pas d'élargissement autonome.

Conséquence centrale : pour toute paire x et p,q,
 τ divise A(x,x)A(p,q)-A(p,x)A(x,q) ; x dégénérée donne 0.
 C'est la version entière des identités B02 2.32–2.37.
 IX.J prendra en charge tous les mineurs, pas ici. Le complément de Schur
 doit être réutilisé et relié aux formules, pas reconstruit.

## IX.I.3 — réduction entière

G connexe, pôles a≠b, H=τ, V=F_ab>0 (H,V convention B02,
adapter horizontal/vertical au projet). J_e=A(ab,e) entier signé.
m=PGCD des |J_e| (positif : divergence en a = H>0).
w=H/m, h=V/m, k=PGCD(H,V), d=PGCD(w,h). Courants réduits J_e/m.

- m divise H par Kirchhoff, V par télescopage le long d'un chemin a–b.
- PGCD des courants réduits = 1 et unicité positive de cette normalisation.
- Le plus petit entier positif qui rend intégral le potentiel unitaire
  mis à la masse vaut w=τ/m : intégralité du potentiel iff intégralité
  de toutes les différences d'arête, par chemins ; ordre de la classe
  du diviseur polaire dans le groupe critique égal à w, index m.
- k=m d et τ=mw, F=mh ; relier au facteur et aux dimensions d'un pavage
  compatible, aux résultats de IX.E/G et à l'orientation duale si disponible.

Ne pas dupliquer IX.E : PrimitiveElectricalArithmetic contient déjà
le facteur k=m*d et primitive_dimension_gcd_dvd_factor (d divise k,
pas d divise m), PotentialDenominators et GroundedIntegerSystems les
outils de dénominateurs. L'apport est la formulation intrinsèque en PGCD
de tous les courants de réseau et son identification, puis l'inégalité
arithmétique plus forte de IX.I.4. Un pavage primitif n'est pas forcément
issu d'un réseau irréductible ; ne pas confondre avec simplicité géométrique.

## IX.I.4 — perfection et réserves critiques

### B02 6.12, 6.13, 6.14, 6.15
La divisibilité de IX.I.2 donne H | V*A(e,e)-J_e².
Donc k | J_e² pour toute e, puis k | m², par valuations premières ou
identité PGCD des carrés. Équivalent à racine carrée supérieure de k
divisant m (si k=u v², u sans facteur carré, racine supérieure=u v).
Comme k=m*d, d | m (6.13). Pour un carré primitif de côté w=h, w | m
(6.14). L'irréductibilité m=1 équivaut à k=1 (6.15), car m | k | m².
Ces énoncés valent sans planéité sous les hypothèses électriques.
Ne pas assimiler divisibilité à perfection.

### B02 6.16
Restreindre d'abord aux réseaux sans boucle, pôles distincts et connexité.
Imperfection : deux arêtes distinctes de même courant absolu non nul.
Triviale : arêtes parallèles ou coupure de deux arêtes isolant une partie
sans pôle (5.22) ; orientation choisie pour comparer les courants signés
égaux. Les deux notions d'imperfection peuvent coexister dans un même réseau.
Non triviale : le couple ne relève d'aucune de ces causes.

Objectif : une imperfection non triviale implique m>1.
Plan de preuve du texte 6.17–6.19 : compléter par n arêtes polaires,
complexité C_n=H+nV ; les transpedances de la source polaire aux anciennes
arêtes restent inchangées. Écrire J_e=J_f=t>0 après réorientation.
La divisibilité de rang-un appliquée au réseau complété donne
 C_n | t(A_n(e,e)-A_n(e,f)).
Il faut établir (éventuellement après échange e,f)
 0 < A_n(e,e)-A_n(e,f) < C_n,
en utilisant le principe du maximum, le flot unitaire et la caractérisation
de l'égalité par une coupure de deux arêtes, avec une arête polaire
supplémentaire qui contraint les pôles à rester du même côté.
Le cas de pont à supprimer et le cas d'égalité zéro sont à contrôler :
les deux différences diagonales ne peuvent être nulles simultanément
hors parallélisme, par positivité. Le passage à la borne stricte n'est
pas encore une preuve complète ; vérifier la démonstration de B02 et
les lemmes de coupures/chemins avant d'engager le lot de formalisation 6.16.
Ne pas postuler les inégalités dans l'énoncé final.

Alors PGCD(H+nV,t)>1 pour tout n≥1. Lemme 6.17 : prendre n égal
au produit des premiers divisant t mais pas H. Un premier commun à
H+nV et t doit diviser H, puis V et t. Donc k>1, et m>1 par 6.15.

### B02 6.11 et 6.20
Résultat auxiliaire : courant nul sur une arête non boucle implique
réductibilité ; si l'arête est un pont, distinguer le cas où elle ne sépare
pas les pôles (elle pourrait effectivement être à courant nul).
Si suppression non déconnectante, formule 2.37 et 0<τ'<τ, alors
J'_e=(τ'/τ)J_e pour les autres arêtes, ce qui force m>1.
ATTENTION : un pont pendant à courant nul peut donner m=1 (arbre),
et une boucle à courant nul également ; l'affirmation générale 6.11
est donc à restreindre à la classe de réseaux admissible (pas de pont
hors trajet polaire pour cette preuve), ou omettre les arêtes nulles
pour le critère de perfection. Vérifier les conventions de B02, plutôt
que généraliser sans précaution.
6.20 : irréductible sans imperfection triviale implique l'injectivité
des modules des courants non nuls. En passant à un pavage via reconstruction
existante, perfection des pièces actives ; pour dire que toutes les arêtes
sont des pièces, ajouter explicitement la non-nullité.

### B02 6.21 : restriction nécessaire
Le texte imprimé p. 327 affirme la perfection de tous les rectangles
dérivés d'un c-net de complexité première selon §5.1. La complétion H+V
première implique PGCD(H,V)=1, donc m=1, mais ne supprime pas les
imperfections triviales. Contre-exemple à une lecture sans restriction :
triangle planaire, τ=3, retirer une arête polaire donne un chemin de
deux arêtes, H=1,V=2, m=1, courants (1,1) et rectangle 1×2 pavé de
deux carrés unités. C'est une imperfection triviale de coupure, conforme
à §5.22. Le cas de deux arêtes parallèles après suppression donne la même
objection. Il faut vérifier si le contexte visé par les auteurs est
la classe filtrée par §5.23 (c-nets de rectangles simples parfaits) ;
ne pas leur attribuer une hypothèse non écrite. Énoncé sûr à formaliser :
complexité première + suppression d'une arête non pont/non boucle
+ absence d'imperfection triviale ⇒ perfection des pièces actives
(sous hypothèses de reconstruction pour le passage géométrique).
Une condition structurelle suffisante, à prouver si pertinente :
c-net simple et sans coupure de deux arêtes (par exemple 3-connexe
avec au moins quatre sommets). Ce n'est pas une réécriture silencieuse
de 6.21, mais une qualification documentée. Approbation demandée.

## Contrôles scientifiques et ordre

Exemples déjà validés IX.H (orientation H) : 32×33 : τ=64, F=66,
m=2, d=1 ; 112×112 : τ=F=37632, m=336, d=112 ;
130×79 : τ=130, F=79, m=1, d=1.
Ainsi k=2,37632,1 divise respectivement 4,112896,1 ; d|m.
Les complétions valent 130, 75264, 209 ; aucune n'est première.
Ces exemples ne démontrent ni la réciproque de 6.16 ni un critère
nécessaire de perfection ; le 32×33 parfait est réductible.
Tester exactement parallèle, chemin, triangle, boucle, pont,
annulation de transfert, changement de sol, contraction des pôles.

Phasage : IX.I.1 puis IX.I.2 (souvent même groupe cohérent si dépendances
et taille le permettent), IX.I.3 en réutilisant IX.E, IX.I.4 après
stabilisation et vérification de 6.16. Groupement technique selon 116,
aucun quota obligatoire. Appliquer 125, compilation séquentielle lorsque
Lean sera autorisé, audit global groupé et relecture scientifique.
Pas de développement IX.J, de canonisation, de symétrie ni de recherche
algorithmique au titre de T16. Aucun changement de METHODOLOGIE,
versions, sources Lean ou référence de validation dans le lot 170.
