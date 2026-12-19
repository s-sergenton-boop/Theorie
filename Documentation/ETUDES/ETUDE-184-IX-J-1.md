# Étude 184 — IX.J.1 : théorie des réseaux électriques pondérés

Date : 18 décembre 2026. Lot exclusivement documentaire.
Référence scientifique inchangée : [bilan 183](../BILANS/BILAN-183.md),
311 modules, 3161 déclarations sélectionnées auditées, 5031 constantes
distinctes inventoriées. IX.I validée (182c), clôturée (183), publiée :
[ad8d08e0060f511e329fa0174cddfeebbb86f70d](https://github.com/s-sergenton-boop/Theorie/commit/ad8d08e0060f511e329fa0174cddfeebbb86f70d).
Lean 4.33.1 ; Mathlib verrouillée à 0df444a360eaa60ab8c11dca51a86af692955474.

## Statut et autorité

Conservation intégrale de l'étude préparatoire autorisée par l'utilisateur.
Cette autorisation documentaire ne vaut pas adoption des conventions proposées,
validation du programme mathématique détaillé ni autorisation de formaliser
ou de découper le programme en missions. Les blocs A–H sont les blocs
scientifiques proposés dans l'étude, pas des missions de production.
Aucune modification de source Lean ni de METHODOLOGIE.md, aucune compilation,
aucune publication. La prochaine publication est réservée à la clôture
d'IX.J. Attendre les instructions de l'utilisateur.

Distinction des statuts :
- **Acquis validés** : résultats unitaires existant dans Théorie au bilan 183.
- **Ressources consultées** : littérature scientifique et API Mathlib repérées
  sur la révision verrouillée ; pas de test Lean de leurs signatures.
- **Résultats attendus** : tous les objectifs A1–H4 ci-dessous, y compris les
  ponts avec l'existant et les exemples. Aucun n'est déclaré validé en tant
  que résultat pondéré par le présent lot. Les énoncés mathématiques sont
  prévisionnels, soumis à réexamen des hypothèses et des preuves.

## 1. Appréciation scientifique générale

IX.J.1 généralise classiquement la théorie électrique unitaire de Théorie.
Il s'agit de prolonger les réseaux à résistances unitaires par les réseaux à
conductances strictement positives, non d'introduire une théorie originale
prématurée. IX.J.2 aura besoin de coefficients symboliques pour les polynômes
d'arbres couvrants ; IX.J.3 de mineurs des laplaciens pondérés ; IX.J.4 d'une
distinction entre différences de potentiel, courants de transfert et
orthogonalité pondérée. IX.K et IX.L bénéficieront de ces fondements métriques.
Conserver la structure combinatoire et distinguer topologie, algèbre,
électricité. Les preuves unitaires déjà disponibles constituent des modèles
pour une éventuelle délégation. T15 et T16 restent de long terme ; aucune
réinterprétation algorithmique ou d'énumération de T16.

## 2. Littérature effectivement consultée

### 2.1 Doyle–Snell (B13)

Peter G. Doyle et J. Laurie Snell, *Random Walks and Electric Networks*,
Carus Mathematical Monographs, vol. 22, Mathematical Association of
America, 1984, 159 p.
[Texte consulté](https://www.stat.yale.edu/~pollard/Courses/251.spring09/Handouts/DoyleSnell.pdf).
[Notice MAA](https://old.maa.org/press/maa-reviews/random-walks-and-electric-networks).

Passages pertinents : §1.3, conservation de l'énergie (p. 49 et suivantes
de la pagination interne), Thomson (p. 51), exercice 1.3.11 (Dirichlet),
§1.4 (Rayleigh). Les démonstrations de Thomson et de la monotonie de Rayleigh
reposent sur des identités algébriques finies et la positivité ; nul besoin
ici d'infrastructure probabiliste. Intérêt élevé pour des preuves ciblées.

### 2.2 Lyons–Peres

Russell Lyons et Yuval Peres, *Probability on Trees and Networks*,
Cambridge Series in Statistical and Probabilistic Mathematics,
Cambridge University Press, 2016.
[Page des auteurs](https://rdlyons.pages.iu.edu/prbtree/).
[Texte consulté](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf).

Chap. 2, référence principale : §2.1 lois d'Ohm et de Kirchhoff (nœuds,
mailles) ; §2.2 conductance et résistance effectives ; §2.3 équivalences
électriques élémentaires, notamment série/parallèle ; §2.4 énergie,
équations (2.7)–(2.10), principe de Thomson (p. 35), exercice 2.13
(Dirichlet dual, p. 36), monotonie de Rayleigh (pp. 35–36).
Lecture ciblée des lois électriques, des identités énergétiques, de
Thomson et de sa formulation duale, de la monotonie.
Intérêt très élevé : organisation cohérente des résultats attendus et
articulation des deux principes variationnels.

### 2.3 De Jong–Shokrieh

Robin de Jong et Farbod Shokrieh, « Metric graphs, cross ratios, and
Rayleigh’s laws », *Rocky Mountain Journal of Mathematics* 52 (2022),
no 4, 1403–1422.
DOI [10.1216/rmj.2022.52.1403](https://doi.org/10.1216/rmj.2022.52.1403).
[Article publié consulté](https://par.nsf.gov/servlets/purl/10425770).
[Prépublication consultée](https://arxiv.org/abs/1810.02638).

§3B–3C, laplaciens combinatoires pondérés et représentation matricielle,
(3-1) Q = B D⁻¹ Bᵀ, avec D diagonale des résistances ; §4 noyaux de
potentiel, déf. 4.3 et propriétés de la résistance effective ;
proposition 5.2, accouplement énergétique des sources, symétrie, positivité
et indépendance de l'inverse généralisé ; §6, coefficients croisés,
indépendance du sommet de référence. Intérêt : continuité avec IX.I,
IX.J.4 et IX.L. La preuve de la prop. 5.2 ramène la forme sur les sources
équilibrées à la forme de Dirichlet sur les potentiels. Ici, viser les
inverses réduits ; différer une théorie générale des inverses généralisés.

Réserve : l'article prend notamment des multigraphes connexes sans boucles
et leurs réalisations métriques. Théorie autorise les boucles et des réseaux
non connexes ; adapter les énoncés avec leurs hypothèses, sans attribuer
aux auteurs ces extensions. Ne pas développer ici les graphes métriques.

Bilan des lectures : Lyons–Peres référence principale électrique,
Doyle–Snell complément variationnel, de Jong–Shokrieh référence matricielle
et liaison avec IX.I. Passages des textes scientifiques effectivement
consultés, pas uniquement notices/résumés, mais pas de prétention à une
lecture intégrale. Les publications historiques originales de Kirchhoff,
Thomson et Rayleigh n'ont pas été réexaminées pour cette étude ; attributions
classiques fondées sur ces références. Aucun nouveau résultat de priorité
historique revendiqué.

## 3. Acquis validés de Théorie (référence 183)

Consultation ciblée via le connecteur GitHub en lecture seule : REPRISE.md,
Documentation/PROGRAMME-IX-I-L.md, Documentation/BILANS/BILAN-183.md,
Documentation/ETUDES/ETUDE-170-BIBLIOGRAPHIE.md, Reseaux/LISTING.md,
Fondations/LISTING.md et les sources ci-dessous. Pas de chargement intégral
du dépôt. Les indications se rapportent aux signatures/sources consultées,
non à une nouvelle validation.

### 3.1 Fondements combinatoires et matriciels

| Module | Acquis unitaires à réutiliser |
|---|---|
| Reseaux/Basic.lean | Network, extrémités, courant = différence de potentiel |
| Graphes/Incidence.lean | Incidence V×E, boucles, incidence_map, incidence_column_sum, transpose_incidence_current, incidence_mulVec |
| Reseaux/Laplacian.lean | Laplacien BBᵀ, symétrie, divergence, forme quadratique |
| Reseaux/RestrictedNetworks.lean | reducedIncidence, restrictions d'arêtes, factorisation de Gram, totale unimodularité de l'incidence réduite |
| Reseaux/EdgeReorientation.lean | Réorientation, incidence, accessibilité et énergie invariantes selon les conventions existantes |
| Reseaux/ReducedLaplacian.lean | zeroExtend, reducedLaplacian_mulVec, injectivité, isUnit et déterminant non nul |

Network permet des arêtes parallèles et des boucles. Ne pas reconstruire
une structure de graphe pondéré indépendante.

### 3.2 Théorie électrique et variationnelle unitaire

| Module | Acquis |
|---|---|
| Reseaux/Energy.lean | sum_mul_divergence, énergie nulle |
| Reseaux/Dirichlet.lean | Reaches, propagation d'égalité, dirichlet_unique |
| Reseaux/DirichletPrinciple.lean | energy_eq_add_of_harmonic, comparaison et égalité |
| Reseaux/ThomsonPrinciple.lean | flowEnergy, sum_current_mul_flow, flowEnergy_eq_add_of_same_divergence, IsUnitFlow et minimum |
| Reseaux/EffectiveResistance.lean | exists_real_dirichlet, IsUnitPotential, existence/unicité, Ceff flux, Reff inverse sous accessibilité |
| Reseaux/EffectiveResistanceProperties.lean | Conservation, symétrie, effectiveConductance_eq_zero_iff |
| Reseaux/PotentialBounds.lean | Troncature intervalTruncation_sq_le, principe du maximum, unitPotential_bounds |
| Reseaux/Rational.lean | Compatibilité matricielle de Q vers R |

En particulier, le prédicat IsUnitFlow et la divergence de flots sont
combinatoires ; les conserver. Réutiliser l'identité de sommation par parties
Network.sum_current_mul_flow plutôt que la redémontrer.

### 3.3 IX.I et exemples

Reseaux/TransferCoefficients.lean : pairSource, groundedPairSource,
groundedTransferPotential, groundedTransfer, divergence, changement de
sol, diagonale, coefficients d'arêtes et passage rationnel-réel.
Reseaux/TransferForms.lean : groundedTransferForm, reducedLaplacian_grounded_posDef,
groundedGeneralPotential, sourceTransfer, symétrie, positivité, énergie et
indépendance du sol. Reprendre leur architecture et leurs preuves lorsque
possible, sans duplication inutile.
Reseaux/ElementaryTwoPole.lean et Reseaux/ElementarySeries.lean :
exemples unitaires, arêtes parallèles, orientations opposées, boucle,
réseaux en série ; modèles pour les régressions pondérées.

Diagnostic : structure combinatoire, incidence, théorie électrique
unitaire, principes variationnels unitaires et transferts unitaires
disponibles. Pondération algébrique, théorie énergétique pondérée et ponts
unitaires–pondérés restent à établir. Généralisation sur des fondements
solides, non construction ex nihilo.

## 4. Mathlib : ressources consultées, non retestées

Révision verrouillée :
https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474

| Module (préfixe Mathlib/) | Ressources effectivement repérées |
|---|---|
| Data/Matrix/Diagonal.lean | Matrix.diagonal |
| Data/Matrix/Mul.lean | diagonal_mul, mul_diagonal, mulVec_mulVec, dotProduct_mulVec, dotProduct_transpose_mulVec, transpose_mul |
| LinearAlgebra/Matrix/PosDef.lean | PosDef, PosSemidef, diagonales, sous-matrices |
| LinearAlgebra/Matrix/NonsingularInverse.lean | mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, mul_nonsing_inv, nonsing_inv_mul |
| Combinatorics/SimpleGraph/LapMatrix.lean | lapMatrix, posSemidef_lapMatrix, noyau et accessibilité |
| LinearAlgebra/Matrix/SchurComplement.lean | Consulté ; non nécessaire au périmètre obligatoire |

LapMatrix traite de graphes simples, non de l'ensemble des multigraphes à
arêtes indexées et boucles de Théorie. Il n'est pas un remplacement direct de
Network. Ressources vérifiées par lecture ciblée de source, pas inventaire
exhaustif de Mathlib, aucune compilation de signatures. Vérifier les
hypothèses exactes et les imports lors d'une phase ultérieure autorisée.

## 5. Conventions proposées (non validées)

G=(V,E) fini, orientation de référence existante. Incidence B de taille
V×E, +1 à tail, −1 à head (colonne nulle pour une boucle). Famille de poids
c:E→K. Deux niveaux :
- algébrique, anneau commutatif quelconque K, aucune positivité requise
  pour les identités matricielles (compatible avec les futurs polynômes
  multivariés d'IX.J.2) ;
- électrique réel, c_e>0, r_e=1/c_e. Ne pas stocker indépendamment r et c.
  La semi-positivité peut être établie sous c_e≥0 ; les conclusions
  d'injectivité, de noyau, etc. exigent la stricte positivité sur les arêtes.
  Les poids nuls ne sont pas des conductances physiques dans cette étape ;
  les poids négatifs ne sont admis que dans les identités algébriques
  sans interprétation électrique.

Gradient (∇p)_e=p_tail(e)−p_head(e) : le courant unitaire existant.
Courant physique I_c(p)_e=c_e(∇p)_e. Divergence de flot arbitraire Bf.
C=diag(c), L_c=B C Bᵀ, donc L_c p=B I_c(p).
Conserver B, ne pas confondre B C avec l'incidence ordinaire (notamment
totale unimodularité). Ne pas introduire prématurément une incidence
avec racines carrées des poids.

Énergie potentielle D_c(p)=Σ_e c_e (∇p)_e².
Énergie de flot E_c(f)=Σ_e r_e f_e².
Identité D_c(p)=pᵀ L_c p=E_c(I_c(p)).
Une somme par arête orientée de référence, pas de facteur 1/2.
Pour les boucles, gradient et courant électrique nuls, mais un flot
arbitraire peut avoir une valeur non nulle (énergie positive).

## 6. Programme scientifique proposé — résultats mathématiques attendus

### Bloc A — Fondements algébriques pondérés

Référence de Jong–Shokrieh, §3. Types finis aux dimensions nécessaires,
anneau commutatif, aucune connexité ni positivité.

- A1. L_c=B C Bᵀ.
- A2. Coefficients (L_c)_{uv}=Σ_e B_{ue} c_e B_{ve}.
- A3. Symétrie.
- A4. Sommes des lignes/colonnes nulles.
- A5. Annulation sur les potentiels constants.
- A6. Linéarité relativement à la pondération.
- A7. Contribution nulle des boucles et invariance sous réorientation.
- A8. Compatibilité par changement d'anneau.
- A9. L_1=L (matrice unitaire existante).
- A10. Laplacien réduit à la frontière S, L_{c,S}=B_S C B_Sᵀ,
  B_S étant l'incidence restreinte aux lignes hors de S.

Socle IX.J.1–3 ; ne pas restreindre à R les identités purement algébriques.

### Bloc B — Lois électriques, énergie, noyau

Lyons–Peres §2.1, §2.4 ; de Jong–Shokrieh §3, §5.

- B1. Ohm : r_e I_c(p)_e=(∇p)_e (c_e>0).
- B2. Loi des nœuds : divergence de I_c(p) = L_c p, avec
  injection prescrite aux sommets et divergence nulle hors sources.
- B3. Conservation globale : Σ_v (Bf)_v=0 pour tout flot.
- B4. Loi des mailles : somme orientée des chutes de tension le long
  d'un chemin fermé nulle. Formulation algébrique : Bk=0 ⇒
  Σ_e r_e I_c(p)_e k_e=0. Utiliser chemins et orientation existants
  lorsqu'adaptés ; sans nouvelle théorie de graphes simples.
- B5. Identité de Green : Σ_v p_v(Bf)_v=Σ_e (∇p)_e f_e ;
  réutiliser Network.sum_current_mul_flow.
- B6. Identités énergétiques D_c(p)=pᵀ L_c p=E_c(I_c(p)).
- B7. L_c semi-défini positif sous c_e≥0.
- B8. Sous c_e>0 : D_c(p)=0 ↔ ∇p=0.
- B9. Sous c_e>0 : noyau L_c = potentiels constants sur chaque composante.

Pas de connexité pour les identités, positivité selon l'énoncé.

### Bloc C — Laplacien réduit et problème de Dirichlet

Frontière S : hypothèse minimale ∀v ∃s∈S, G.Reaches v s
(chaque composante rencontre S), conductances strictement positives.

- C1. Positivité définie de L_{c,S}.
- C2. Injectivité, inversibilité, déterminant non nul.
- C3. Réciproque : composante ne rencontrant pas S ⇒ L_{c,S} singulier
  (témoin : indicatrice de cette composante).
- C4. Existence et unicité de p avec p|_S=q et (L_c p)_v=j_v
  pour v∉S, données de frontière et injections intérieures arbitraires.
- C5. Expression de la solution par inverse réduit : extension de q,
  puis correction par prolongement par zéro d'une solution réduite,
  avec second membre intérieur j−L_c(extension q).
- C6. Réseau connexe, source équilibrée Σ_v j_v=0 : existence d'un
  potentiel mis à la masse (g) vérifiant L_c p=j partout. L'équation au
  sol résulte de la conservation globale.
- C7. Unicité à constante additive près sur réseau connexe.

Cas limites : sommets isolés, S=V (matrice d'indice vide), réseau non
connexe, composante non rencontrée par S, S=∅ et V non vide.
Ne pas remplacer systématiquement l'accessibilité de la frontière par
la connexité globale.

### Bloc D — Principe de Dirichlet pondéré

Doyle–Snell exercice 1.3.11 ; Lyons–Peres exercice 2.13. p harmonique hors
S, q avec les mêmes valeurs sur S ; c_e>0.

- D1. D_c(q)=D_c(p)+D_c(q−p).
- D2. D_c(p)≤D_c(q).
- D3. Égalité ↔ ∇q=∇p ; sous accessibilité de S, q=p.
- D4. Principe maximum/minimum : sous accessibilité, des valeurs
  imposées dans [m,M] entraînent m≤p_v≤M partout. Réutiliser troncature.
- D5. Tension unitaire : 0≤p_v≤1, |(∇p)_e|≤1, |I_c(p)_e|≤c_e.
  La borne 1 pour le courant physique ne subsiste pas en général.

L'identité variationnelle découle de Green et du terme croisé nul.
Existence et unicité via C ; pas besoin de connexité globale.

### Bloc E — Principe de Thomson pondéré

Doyle–Snell Thomson ; Lyons–Peres (2.8)–(2.10). c_e>0,
f de même divergence que I_c(p).

- E1. Σ_e r_e I_c(p)_e (f_e−I_c(p)_e)=0.
- E2. E_c(f)=E_c(I_c(p))+E_c(f−I_c(p)).
- E3. E_c(I_c(p))≤E_c(f).
- E4. Égalité ↔ f=I_c(p).
- E5. Caractérisation : parmi les flots de divergence donnée (réalisée
  par un courant électrique), le courant est l'unique flot orthogonal,
  pour la forme de poids r, à tous les flots de divergence nulle. En
  particulier les circulations sur des boucles ont un courant nul.

Pas de connexité pour les identités lorsque p est donné. Pour le flot
d'une source équilibrée prescrite on utilise C sous connexité ; conserver
le prédicat IsUnitFlow existant. Ne pas construire ici les matrices de
projection de IX.J.4.

### Bloc F — Conductances et résistances effectives

Pôles distincts a,b, c_e>0, tout sommet rejoint au moins un pôle.
Pour la résistance réelle et le flot unitaire, exiger a rejoint b.
Lyons–Peres §2.2, §2.4 ; Doyle–Snell ; de Jong–Shokrieh §4.

- F1. Potentiel unitaire u (u_a=1, u_b=0, harmonique ailleurs) existe
  et est unique.
- F2. C_eff(a,b)=(L_c u)_a, flux au pôle d'injection.
- F3. C_eff(a,b)=D_c(u).
- F4. C_eff(a,b)=min des D_c(p) sous p_a=1, p_b=0.
- F5. C_eff≥0 ; C_eff=0 ↔ pôles déconnectés.
- F6. C_eff(a,b)=C_eff(b,a).
- F7. Si pôles reliés, R_eff=1/C_eff, strictement positive et symétrique.
- F8. Potentiel de courant unitaire u/C_eff et flot physique associé ;
  chute de tension R_eff.
- F9. R_eff(a,b)=min E_c(f) sous Bf=δ_a−δ_b ; unique minimiseur.
- F10. Homogénéité sous λ>0 : C_eff,λc=λ C_eff,c ;
  R_eff,λc=R_eff,c/λ.
- F11. Rayleigh, même réseau, 0<c_e≤c'_e :
  C_eff,c≤C_eff,c' ; R_eff,c'≤R_eff,c quand définies.
  Corollaire variationnel classique, recommandé dans IX.J.1,
  sans généraliser à toutes les transformations électriques.

Ne jamais interpréter l'inverse totalisé de Lean à 0 comme une résistance
physique nulle pour des pôles déconnectés. Conserver les hypothèses
existantes ; différer le cadre des réels étendus.

### Bloc G — Expression matricielle des résistances et interface avec IX.I

Extension limitée proposée, non encore approuvée. De Jong–Shokrieh
prop. 5.2 et §6 ; reprendre TransferCoefficients et TransferForms.
Réseau connexe, c_e>0, g sommet mis à la masse ; sources s,t de somme
nulle et restrictions s_g,t_g hors g.

- G1. Potentiel mis à la masse, partie intérieure L_{c,g}⁻¹ s_g.
- G2. Forme Z_c(s,t)=s_gᵀ L_{c,g}⁻¹ t_g.
- G3. Symétrie et bilinéarité.
- G4. Indépendance du sol sur sources équilibrées.
- G5. Expression énergétique : produit croisé des gradients pondérés
  (ou des courants physiques avec poids r).
- G6. R_eff(a,b)=s_ab,gᵀ L_{c,g}⁻¹ s_ab,g, pôles distincts.
- G7. Pont avec formes et coefficients de transfert d'IX.I sous c=1.

Pour les sources associées aux extrémités des arêtes e et f,
Z_c(e,f) mesure le transfert de potentiel ; le coefficient de courant
Y_{f,e}=c_f Z_c(e,f). Symétrie naturelle de Z_c, pas nécessairement de Y
dans la base ordinaire. Ne pas confondre ces objets ; ne pas formaliser
les matrices de projection et identités déterminantales d'IX.J.4 ici.

### Bloc H — Compatibilité, invariance, exemples exacts

- H1. Spécialisation c=1 : courant, L complet/réduit, énergies, potentiels,
  C_eff/R_eff, coefficients de transfert en cohérence avec Théorie.
- H2. Réorientation : signe des courants concernés, invariance énergie
  et grandeurs effectives.
- H3. Compatibilité rationnel–réel pour l'inverse réduit et les
  grandeurs effectives sous les hypothèses nécessaires. Limiter à
  l'interface matricielle et électrique utile, pas toute la théorie
  variationnelle sur Q.
- H4. Exemples attendus de certification (aucun test Lean exécuté) :

  Série a→v→b, c₁=2, c₂=3, u_a=1, u_b=0 : u_v=2/5,
  courants sous tension unitaire 6/5 sur chacune, C_eff=6/5,
  R_eff=5/6 ; courant unitaire 1 sur chacune.

  Parallèles de conductances 2,3 orientées en sens opposés entre a et b,
  boucle de conductance 7 : C_eff=5, R_eff=1/5,
  sous tension unitaire courants signés +2,−3,0 ; sous courant total
  unitaire +2/5,−3/5,0. Boucle sans contribution au courant physique ;
  orientation sans effet sur les grandeurs effectives.

  Pôles déconnectés : C_eff=0, pas de flot unitaire ni de Reff réelle
  dans les conventions retenues. Composante ne rencontrant pas S :
  laplacien réduit singulier. Spécialisation unitaire comparée aux
  exemples déjà validés. Valeurs mathématiques de référence, pas
  résultats de compilation.

## 7. Dépendances et appréciation prévisionnelle des difficultés

| Bloc | Dépendances principales | Difficulté |
|---|---|---|
| A | Acquis combinatoires/matriciels | Modérée |
| B | A | Modérée |
| C | A, B | Élevée |
| D | B, C | Modérée |
| E | B ; C pour existence | Modérée |
| F | C, D, E | Modérée à élevée |
| G | C, F et IX.I | Modérée à élevée |
| H | Blocs concernés | Variable |

A→B→C, puis D et E (les identités de E peuvent déjà suivre B).
F suit C,D,E ; G dépend notamment de C,F et IX.I ; H assure les ponts
et régressions. Chemin critique A–C. Huit blocs scientifiques, pas
nécessairement huit lots ni huit conversations ; aucune décomposition
en missions ni interface Lean fixée par cette étude.

## 8. Périmètres différés

IX.J.2 : théorème pondéré de la matrice-arbre, polynômes générateurs.
IX.J.3 : tous les mineurs. IX.J.4 : matrices de projection, courants de
transfert et identités déterminantales. IX.K : réseaux entiers, groupes
discriminants ; IX.L : géométrie des graphes métriques.
Différer les marches aléatoires pondérées, réseaux infinis, transformations
pondérées générales, étoile-triangle, pseudo-inverse Moore–Penrose,
théorie métrique complète de la résistance effective. Ne pas remettre en
cause leur pertinence, mais préserver le périmètre d'IX.J.1.

## 9. Expérimentation méthodologique (proposition, non changement durable)

Application prévue à l'intégralité d'IX.J.1, sous supervision. Les
conversations Instant indépendantes travailleront dans ~/TheorieLaboratoire
sur la production de preuves et corrections techniques ciblées, validation
locale des candidats. La conversation principale conserve étude
scientifique, objectifs, hypothèses, interfaces, sélection, intégration
dans ~/Theorie, audit et certification finale, clôture documentaire.
Aucune conversation déléguée ne doit modifier l'installation principale,
décider d'une architecture concurrente, redéfinir les objets communs,
affaiblir silencieusement les énoncés ou substituer des hypothèses inutiles.

Contrat général envisagé pour de futures missions, non missions actuelle :
objectif précis et référence, acquis nécessaires, énoncés/hypothèses
déterminés au préalable, dépendances autorisées, compilation ciblée sans
avertissement et contrôle des axiomes, signalement des difficultés et
propositions de changement d'énoncé. Règles des lots 116/125 inchangées.
La certification finale demeure sous la responsabilité principale.

Évaluer après intégration et certification : quota principal, interventions
manuelles, taux de réussite initiale des preuves, rectifications
scientifiques, coût d'intégration et qualité finale ; non pas seulement
coût de production des preuves. Ne pas modifier METHODOLOGIE.md à ce stade.

## 10. Conclusion — proposition soumise à approbation

Appréciation : justification bibliographique très forte, continuité très
forte, maturité des prérequis élevée, intérêt fondamental pour IX.J.2–4 et
élevé pour IX.K/L, faible risque de développements originaux prématurés,
aptitude élevée à la délégation sous contrôle des interfaces.

Recommandations (à décider par l'utilisateur) :
1. conserver Network et introduire la pondération sans dupliquer la
   structure combinatoire ;
2. fondements matriciels sur anneau commutatif, puis théorie réelle à
   conductances positives ;
3. inclure Rayleigh (F11) et l'expression matricielle pondérée des
   résistances (G) dans les limites précisées ci-dessus.

Recommandation d'approbation des blocs A–H. T15/T16 restent objectifs de long
terme sans imposer artificiellement les orientations intermédiaires.
L'enregistrement est autorisé, pas la formalisation ni la décomposition
en missions. Aucun fichier Lean, aucune compilation, aucun accès distant
en écriture. Référence scientifique 183 conservée. Attendre les instructions.
