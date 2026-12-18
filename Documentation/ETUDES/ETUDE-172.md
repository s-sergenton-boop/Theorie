# Lot 172 — IX.I.1 (complément) et IX.I.2 (rang un)

171a : retour utilisateur, compilation ciblée réussie (7 s, 2126 jobs),
aucun avertissement dans le rapport filtré, 39 déclarations contrôlées
par #print axioms, axiomes usuels seulement. Pas d'audit global nouveau.
Les résultats de 171a sont consignés comme acquis formellement dans ce périmètre.

## Sources et décisions

B02 §§2.2–2.3 et étude préparatoire 170 : réciprocité, identités croisées,
transformations, déterminants, divisibilité. Pas de nouvelle attribution
historique ni de lecture intégrale des originaux de Sherman–Morrison/Woodbury.
Révision Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, sources consultées :
LinearAlgebra/Matrix/BilinearForm, PosDef, Hermitian, NonsingularInverse,
SchurComplement, Determinant/Basic, Data/Matrix/Mul,
Algebra/BigOperators/Group/Finset/Basic. Résultat de la recherche ciblée :
Mathlib contient déjà Matrix.add_mul_mul_inv_eq_sub (Woodbury avec facteur
central inversible) et add_mul_mul_inv_eq_sub' (variante). Spécialiser le
premier à C=1 pour absorber le facteur central dans une matrice rectangulaire
sans exiger son inversibilité. Réutiliser Matrix.det_add_mul, toBilin',
PosDef.inv. Ne pas redévelopper les compléments de Schur déjà acquis.
Sources du projet consultées au commit 169 : ReducedLaplacian, Laplacian,
Energy, Dirichlet, Basic, PolarEdgeCompletion, PolarCrossIncidence,
PolarConnectivity, GroupesCritiques/PolarLaplacianUpdate,
EffectiveDeterminants, RestrictedNetworks, GraphicDeletion, GraphicContraction,
PolarTutte et Incidence. Le module 171a compilé est lu depuis le candidat
local préparé et confronté au retour utilisateur.

## IX.I.1 — formes et transpedances

TransferForms (28 déclarations candidates) :
BilinForm réelle/rationnelle/générale sur coordonnées réduites ; pour les
sources pleines s,t de somme nulle, la restriction au complément du sol
est une coordonnée fidèle et l'expression t^T L_g^(-1) s est indépendante du
sol. Argument : les potentiels résolvent le système hors sol, conservation
donne l'équation restante, potentiels de divergence égale diffèrent d'une
constante. Forme = produit scalaire des courants pour les deux sources
équilibrées. Énergie du potentiel réduit non nulle pour un vecteur non nul
sous connexité : énergie nulle entraîne courant nul, potentiel constant,
nul au sol. Mathlib fournit la positivité de l'inverse. Pour s de somme
nulle non nul, sa restriction n'est pas nulle (la somme totale détermine
la coordonnée omise). Positivité définie ainsi obtenue, sans imposer que
les couples de sommets forment un espace vectoriel libre.
Transpedances entières : symétrie par adjugée, composition, inversion des
couples, paires dégénérées, formule des quatre diagonales via 171a.

## IX.I.2 — mise à jour de rang un

Fondations/RankOneUpdates (6 déclarations candidates) : forme de Woodbury
sans facteur central explicite, lemme du déterminant de rang un spécialisé
à l'indice Unit, condition de singularité, identité de Sherman–Morrison.
Preuve de la spécialisation sur vecteur : A inversible, x=A^(-1)b,
y=A^(-1)u, c=l(v^T x)/(1+l v^T y). Le candidat x-cy vérifie
(A+l uv^T)(x-cy)=b. Le déterminant garantit l'unicité sous dénominateur
non nul. L'identité matricielle suit par égalité des actions sur tous
les vecteurs. Le déterminant utilise directement le résultat de Mathlib.

Reseaux/ElectricalRankOne (13 déclarations candidates) : nouvelle colonne
s signée de l'incidence (zéro si boucle), mise à jour +ss^T ou -ss^T
via les indices Option et erase e ; aucun aplatissement des parallèles.
Pour tout sol, coefficient Z'=Z-l Z(p,x) Z(x,q)/(1+l Z(x,x)),
l=+1 ou -1, sous connexité des réseaux avant et après. Le déterminant
de suppression s'annule ssi Z(x,x)=1 avant suppression (pas d'affirmation
d'inverse en ce cas). Le nombre d'arbres suit du déterminant. Multiplier
la formule électrique avec l=1 par les déterminants entiers donne
τ(A'-A)=A(p,q)A(x,x)-A(p,x)A(x,q). Par conséquent τ divise ce mineur
croisé, y compris si un couple dégénère. Cette divisibilité prépare IX.I.4
sans anticiper la formalisation des théorèmes de réduction.

Contraction et applications supplémentaires de la transformation restent
à traiter dans IX.I.2. Les preuves ci-dessus sont préparées mais les trois
modules du lot sont candidats : validation Lean locale nécessaire.
47 déclarations nouvelles ; le nombre est un constat, non un objectif
quantitatif. Compilation séquentielle des deux modules indépendants,
puis du troisième si les deux réussissent. Aucune modification Lean
historique, aucun audit global avant la clôture selon 116/125.

## Retour 172 — correctif 172a

Installation locale des 13 fichiers confirmée (REPRISE : 9488 caractères).
Le build ciblé de TransferForms échoue sur l'application de IsSymm
(un accès par .eq est nécessaire) ; celui de RankOneUpdates échoue
sur la docstring placée avant omit et sur l'instance Unique n demandée
par la réécriture non spécialisée de Matrix.det_unique. Un avertissement
unnecessarySeqFocus est rapporté pour field_simp. ElectricalRankOne
n'a pas été compilé, par dépendance. Les sorryAx imprimés sont des axiomes
de récupération après erreur ; aucune validation des modules en échec.
Vérifications ciblées dans Mathlib verrouillée : BilinearForm/Properties
(utilisation de IsSymm.eq), Matrix/SchurComplement (det_add_mul) et
Matrix/Determinant/Basic (det_unique prend la matrice en argument).
Le correctif spécialise det_unique à la matrice d'indice Unit, place
omit avant sa docstring (également les trois occurrences du module
électrique) et retire le combinateur superflu. Les 47 énoncés,
hypothèses scientifiques et directives d'audit sont conservés.
Les trois modules restent candidats jusqu'au build ciblé et au contrôle
des axiomes. Aucun audit global ni nouvelle orientation.

## Retour 172a — correctif 172b

Installation des quatre fichiers confirmée. Builds ciblés réussis :
- TransferForms : 2142 jobs, 7,1 s pour le module, 28 déclarations ;
- RankOneUpdates : 1695 jobs, 1,5 s pour le module, 6 déclarations.
Pour les deux modules, seuls les axiomes usuels et aucun avertissement
rapporté. Ces 34 déclarations sont validées dans ce périmètre ciblé.
ElectricalRankOne : deux erreurs de simplification (double négation
après transformation de la formule de suppression ; équivalence entre
1-Z=0 et Z=1), et avertissements pour un argument simp inutilisé
et unnecessarySeqFocus. Le correctif normalise explicitement la double
négation, établit l'équivalence linéaire par les deux implications et
retire le combinateur superflu après field_simp. Les 13 énoncés demeurent
inchangés ; aucune modification des deux modules compilés. Vérification
de leur empreinte avant installation, build ciblé du troisième et contrôle
de ses axiomes. Aucun audit global ni clôture d'orientation anticipée.

## Validation ciblée 172b
ElectricalRankOne compilé (2151 jobs, 6 s), 13 déclarations, axiomes usuels uniquement, aucun avertissement rapporté. Avec 172a, 47 déclarations validées dans le périmètre ciblé ; audit global différé et référence 169 inchangée.
