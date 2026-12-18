# Lot 173 — IX.I.2 : contraction électrique et loi quantitative de Rayleigh

## État préalable

172b : installation de deux fichiers, compilation ciblée de
ElectricalRankOne réussie (2151 jobs, 6 s), 13 noms contrôlés,
axiomes usuels seulement, aucun avertissement rapporté. Avec 172a,
les 47 déclarations du lot 172 sont donc validées dans leur périmètre ciblé.
Référence globale 169 inchangée ; audit global différé selon 116/125.

## Source scientifique

Robin de Jong et Farbod Shokrieh, *Metric graphs, cross ratios, and
Rayleigh's laws*, Rocky Mountain Journal of Mathematics 52 (2022), no 4,
1403–1422. [Article publié](https://par.nsf.gov/servlets/purl/10425770).
[Prépublication](https://arxiv.org/abs/1810.02638).
Lecture ciblée effective du texte publié : introduction, théorème B et
(1-1)–(1-3), définition 6.1 et lemme 6.2, proposition 8.1 et théorème 8.2
avec sa démonstration (pp. 1420–1421). Pas de revendication de lecture
intégrale. L'article rapporte également des expressions équivalentes
dans sa référence [11], non consultée ici. Pas d'attribution de priorité
historique aux auteurs. La contraction y est un court-circuit ; la
projection orthogonale sur le complément de la projection de l'arête
dans l'espace des coupures fournit la formule générale d'énergie.

## Spécialisation retenue

Sous connexité du réseau G, avec x=tail(e), y=head(e), le coefficient
Z(ab,cd) est le rapport croisé de l'article (convention de signes
compatible grâce à la réciprocité démontrée en 171a).
Pour x≠y, résistance R=Z(xy,xy)>0, paires a,b et c,d arbitraires :
Z_{G/e}(ab,cd)=Z_G(ab,cd)-Z_G(ab,xy) Z_G(xy,cd)/R.
Les arguments du réseau contracté sont les images de g,a,b,c,d.
En diagonale, retrancher Z_G(ab,xy)^2/R donne la version quantitative
de Rayleigh, puis la monotonie. Pour les boucles, paires x=y, tous les
coefficients faisant intervenir xy sont nuls ; la correction est nulle
dans la formule Lean (division totalisée). Ceci explicite un cas
dégénéré du modèle indexé de Theorie, distinct d'une contraction de
segment métrique non trivial dans l'article.

## Preuves candidates et dépendances

9 déclarations, module Reseaux/TransferContraction. Réutilisation des
types et chemins de contraction graphique de GraphicContraction, de
RestrictedNetworks, de l'intégration par parties d'Energy, de
laplacian_mulVec_divergence et mulVec_smul (signature Mathlib consultée
au commit verrouillé), de Dirichlet, des formes 172a et coefficients
171a. Sources consultées au commit 169 ; modules récents lus depuis
les candidats locaux et leurs rapports de compilation.
Une tension u descend si u(x)=u(y). L'intégration par parties sur le
mineur est identique à celle du réseau original pour les potentiels
tirés en arrière, l'arête supprimée donnant un produit nul. La
connexité descend par les chemins de GraphicContraction. Positivité
de la diagonale pour une paire non dégénérée par sourceTransfer_pos.
Poser p=potentiel de ab, q=potentiel de xy, k=Z(ab,xy)/Z(xy,xy).
La tension u=p-kq est égale aux extrémités de e et descend. Pour
tout sommet contracté, tester l'intégration par parties avec son
indicatrice ; le terme de source xy s'annule, et on obtient la
divergence de la paire ab transportée. L'unicité des différences
de potentiel fournit la formule. Il s'agit d'une preuve adaptée
aux acquis de Theorie, non de la reproduction de la projection
pondérée de l'article. La forme générale pour mesures arbitraires
et la projection pondérée ne sont pas déclarées formalisées.

Les deux modules validés 172a et le module validé 172b restent
inchangés. Aucun nouveau choix de direction, aucun audit global
anticipé. 173 candidat jusqu'à compilation et contrôle local.

## Retour 173 — correctif 173a

Installation locale des 12 fichiers confirmée (REPRISE : 9577 caractères).
Le build ciblé échoue sur une unique erreur syntaxique : la docstring
de contractEdge_reaches précède omit au lieu de le suivre. Les neuf
directives #print axioms ont toutes rapporté les seuls axiomes usuels ;
aucun sorryAx ni avertissement dans le rapport transmis. La compilation
ayant néanmoins échoué, aucune promotion du lot à ce stade. Le correctif
déplace seulement la docstring ; aucun énoncé ni terme de preuve modifié.
Contrôle textuel des autres occurrences de omit dans ce module, puis
compilation ciblée à relancer. Audit global différé.

## Validation ciblée 173a
Compilation réussie (2153 jobs, 7,2 s), neuf déclarations contrôlées, axiomes usuels seulement, aucun avertissement rapporté. Audit global différé ; référence 169 inchangée.
