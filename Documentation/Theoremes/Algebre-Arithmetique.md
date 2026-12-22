# Algèbre matricielle et arithmétique

État 119e, consolidé en transition 121. T07, T08, T09.

**Statut :** énoncés présents dans les sources, validation formelle globale 119e rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

**Actualisation E7 :** état scientifique courant 189, IX.J.3 validée en P3 ; les notices historiques conservent leur portée datée. Voir [état de référence](../ETAT-REFERENCE.md).

## Acquis et portée
Dirichlet, Thomson, Schur, déterminants, TU, Cauchy-Binet, forêts et arbres unitaires. C=τ/F, R=F/τ sous hypothèses. H primitif divise les déterminants à deux pôles des niveaux et composantes, W par transposition. Dimensions et côtés primitifs ≤2^n, finitude à ordre fixé modulo équivalence, sans canonisation ni algorithme. Extensions pondérées intégrées en 185–187 ; théorème général des mineurs quelconques non orientés pondérés acquis en 189. Voir les sections IX.J.1–3 ci-dessous.

## Limites et distinctions
Déterminants principaux unitaires ; une racine donne les arbres, deux racines les forêts séparant les pôles. Pour les formules de résistance, pôles distincts et reliés. Le théorème général pondéré des mineurs quelconques (189) vaut sur un anneau commutatif, sans hypothèse de positivité, de connexité ni d’inversibilité. Les interprétations électriques conservent leurs hypothèses propres. Pas de canonisation générale.

## Correspondances Lean
`Network.reducedLaplacian_det_eq_card_rootedSpanningForests`, `Network.reducedLaplacian_singleton_det_eq_card_spanningTrees`, `finite_tilingClassesOfOrder`.

Modules structurants : [Reseaux/DirichletPrinciple.lean](../../Reseaux/DirichletPrinciple.lean), [Reseaux/ThomsonPrinciple.lean](../../Reseaux/ThomsonPrinciple.lean), [Reseaux/BlockResponse.lean](../../Reseaux/BlockResponse.lean), [Reseaux/ForestEnumeration.lean](../../Reseaux/ForestEnumeration.lean), [Pavages/PrimitiveBounds.lean](../../Pavages/PrimitiveBounds.lean), [Pavages/TilingFiniteness.lean](../../Pavages/TilingFiniteness.lean).

## Provenance et lectures
B02 §3, B07, B11–B21. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). .

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L305–327

#### 046 — Orientation algébrique approuvée, premier module
L’utilisateur approuve l’orientation algébrique, arithmétique et combinatoire des réseaux. À son achèvement : bilan critique et examen de la pertinence d’une nouvelle conversation, REPRISE.md actualisé. Jalons révisables : I.1 systèmes entiers ; I.2 potentiels et courants multipliés par le déterminant réduit ; I.3 divisibilité des dimensions primitives ; I.4 conductance/résistance effective et principe de Dirichlet ; I.5 unimodularité de l’incidence ; I.6 arbres et forêts ; I.7 bornes et finitude ; I.8 audit et reprise critique.
- Reseaux/IntegerSystems.lean : `det_mul_solution_of_map` (anneaux commutatifs, homomorphisme f, f(A)x=f(b) implique f(det A)x=f(adj(A)b), sans non-nullité) ; `rat_solution_den_dvd_det` (système entier, solution rationnelle, déterminant non nul : chaque dénominateur réduit divise |det A|) ; `rat_solution_lcm_den_dvd_det` (même propriété pour leur PPCM). Déductions de la comatrice et des lemmes Mathlib, indépendantes des pavages. L'indexation vide est admise.
- Validation locale : précontrôle Lean du module puis Verifier.sh --audit terminés avec code 0 en 046 ; contrôler le journal transmis pour le décompte et les axiomes. Aucun autre résultat des jalons I.2–I.8 n'est annoncé validé. 025 reste suspendue.


#### 047 — Multiplicateur entier de Dirichlet (I.2)
Le journal 046 transmis par l’utilisateur confirme le build et l’audit (43 modules, 307 déclarations, axiomes usuels). REPRISE.md comptait 8 678 caractères. Déduction algébrique motivée par B02 §2 et les résultats 032–033, 046 ; aucun nouveau théorème combinatoire attribué à ces sources. Pour frontière B, données entières q sur B, divergences entières j hors B, poser w = q dans les réels et z = u−w à l’intérieur, prolongé par zéro. Alors Mz = j−Lq (restriction intérieure). La comatrice de 046 donne det(M)z entier, donc det(M)u entier. Les différences et sommes signées transmettent cette propriété. Même si M est singulière, l’identité de multiplication reste vraie ; l’accès de chaque sommet à B donne séparément det(M) ≠ 0. Pas de perfection, planarité ou connexité globale requise. Conductances unitaires.
- Reseaux/DeterminantDirichlet.lean : `Network.reducedLaplacian_int_det_ne_zero`, `Network.det_mul_potential_integral`, `Network.current_integral_of_potential_integral`, `Network.divergence_integral_of_current_integral`, `Network.det_mul_dirichlet_integral`. Les deux lemmes de propagation admettent un multiplicateur entier arbitraire. Le théorème final réunit non-nullité et trois propriétés d’intégralité ; inclut les sources intérieures non nulles. Frontière totale et types finis vides admis sous les hypothèses données.
- Précontrôle et Verifier.sh --audit code 0 en 047 ; décompte et axiomes à confirmer sur le journal transmis. Prochain jalon I.3 : appliquer aux pavages (niveaux et composantes), normaliser par H, puis utiliser le PGCD des côtés primitifs. Ne pas confondre déterminant signé, valeur absolue, dimension naturelle et PGCD des dimensions. I.4–I.8 et 025 inchangés.


#### 048a — Dimensions primitives et déterminants (I.3, première partie)
047 validée par le journal utilisateur : 44 modules, 312 déclarations, axiomes usuels. REPRISE.md : 8 989 caractères. B02 §2 et déduction 033 : pour hauteur naturelle h>0 et côtés naturels a_i de PGCD 1, si D a_i/h = k_i entier, alors |D| a_i = h |k_i|. Prendre le PGCD des deux familles donne |D| = h gcd_i |k_i| ; aucun besoin d'une nouvelle théorie de Bézout. Appliquer le multiplicateur 047 au potentiel divisé par H avec frontière {bas,haut}, valeurs 0 et 1, divergence intérieure nulle. Le résultat de divisibilité seul reste vrai si D=0 ; l'accès à la frontière assure séparément la non-nullité. Aucune perfection, simplicité, planarité ou théorie matrice-arbre nécessaire.
- Pavages/DeterminantDivisibility.lean : `dvd_natAbs_of_primitive_ratios`, `Tiling.height_dvd_det_of_network` (réseau compatible quelconque), `Tiling.levelReducedDet` (déterminant signé), `Tiling.levelReducedDet_ne_zero`, `Tiling.height_dvd_levelReducedDet`, `Tiling.width_dvd_transpose_levelReducedDet`. La hauteur/largeur naturelle est fournie avec égalité de son image réelle ; son existence découle de IsPrimitive.isIntegral et de la positivité. Pas de nouvelle définition de primitivité. La normalisation utilise la même identité de divergence que le lemme privé de Pavages/Rational.lean ; aucune modification de cette source validée.
- Précontrôle initial 048a échoué (normalisation du PGCD et réécriture sous les sommes) ; correctif 048a2 : précontrôle et audit code 0 ; décompte à confirmer sur le journal utilisateur. Prochain : spécialisation au réseau des composantes, non-nullité, PGCD des deux déterminants et transposition. Le jalon I.3 n'est pas encore clos. 025 suspendue ; consigne de bilan critique en fin d'orientation maintenue.


#### 048b — Déterminants des composantes et PGCD (I.3, seconde partie)
Journal 048a2 transmis : 45 modules, 318 déclarations auditées, axiomes usuels. REPRISE.md : 8 965 caractères. Les deux erreurs de 048a sont résolues ; deux avertissements nouveaux de tactique ring superflue à DeterminantDivisibility:34 (à nettoyer ultérieurement sans changer les énoncés).
- Pavages/ComponentDeterminant.lean : Tiling.componentReducedDet (déterminant entier signé, frontière formée des deux pôles), componentReducedDet_ne_zero, height_dvd_componentReducedDet, width_dvd_transpose_componentReducedDet, height_dvd_gcd_reducedDets, width_dvd_transpose_gcd_reducedDets. Application directe du théorème 048a2, à l'aide de finite_components, Fintype.ofFinite, des valeurs aux pôles, de Kirchhoff local et du courant géométrique. L'accessibilité de la frontière est utilisée pour la non-nullité, pas pour la divisibilité. Le PGCD des valeurs absolues fournit une contrainte commune. Aucun rapport de divisibilité entre les deux déterminants n'est affirmé. Pas de perfection, simplicité, planarité ou théorie matrice-arbre requise. Motivation : B02 §2, B08 et 033 ; déduction du projet, non attribution d'un énoncé textuel à ces auteurs.
- Précontrôle et audit code 0 en 048b ; décompte à confirmer sur le journal utilisateur. I.3 achevé sous réserve du journal. Prochain : I.4, résistance/conductance effective et principe variationnel de Dirichlet ; comparer les définitions et hypothèses (accessibilité de la frontière versus connexion des deux pôles) dans la littérature avant le choix Lean. Puis I.5–I.7, et bilan critique I.8 avec examen d'une nouvelle conversation. 025 suspendue.

### Extrait L350–376

- Reseaux/Projection et Pavages/LevelProjection. levelProjection surjective préserve pôles et extrémités. Courants et énergie identiques pour un potentiel tiré en arrière. divergence_eq_sum_fiber avec [DecidableEq U] donne la divergence par hauteur comme somme des divergences locales. La loi locale de 040 reste indépendante. Aucun transfert automatique de planéité.


#### 051 — Existence réelle et grandeurs effectives (I.4)
050 confirmé par le journal utilisateur : 47 modules, 328 déclarations, axiomes usuels, aucun avertissement nouveau ; REPRISE.md 8987 caractères. B13–B15 et B07, étude 049 et accord 050. 051 : Reseaux/EffectiveResistance.lean.
- exists_real_dirichlet : frontière finie B, valeurs réelles q et divergences intérieures réelles j arbitraires. Sous accès à B, résoudre le réduit Mz=(j−Lq)|intérieur, puis u=q+zeroExtend z. Unicité par dirichlet_unique (existant).
- IsUnitPotential, exists_unitPotential, unitPotential_unique, unitPotential, unitPotential_spec : existence/choix et unicité sous accès à {a,b} et pôles distincts pour l'existence. energy_eq_divergence_of_unitPotential : E(u)=div u(a).
- effectiveConductance, effectiveConductance_eq_of_unitPotential, effectiveConductance_eq_energy, effectiveConductance_le_energy, effectiveConductance_nonneg, effectiveConductance_pos : flux du potentiel normalisé, calcul indépendant du témoin, égal à l'énergie minimale, non négatif et strictement positif si Reaches a b. effectiveResistance, effectiveResistance_pos : inverse positif sous cette connexion. Les réseaux peuvent comporter boucles et parallèles. La réciproque conductance nulle si pôles déconnectés, la symétrie, le flux opposé et les applications aux pavages restent à établir ; ne pas les déclarer validés.
- Précontrôle/build/audit avec code 0 en 051 si ce registre a été installé par le script ; décompte et avertissements à confirmer par le journal utilisateur. Prochain : applications aux pavages, puis Thomson et Schur ; voir 049. I.5–I.8 inchangés. 025 suspendue.


#### 052a — Propriétés générales des grandeurs effectives (I.4)
051 confirmé par le journal utilisateur : 48 modules, 343 déclarations auditées, axiomes usuels, aucun avertissement nouveau, REPRISE.md 9021 caractères. Étude B07/B13–B15 en 049, choix approuvés en 050. 052a, Reseaux/EffectiveResistanceProperties.lean : divergence_div (normalisation, y compris scalaire nul par convention de corps), sum_divergence_eq_zero (sommation par parties avec poids constant 1), divergence_poles_eq_neg (flux opposés), energy_const_sub (invariance de l'énergie par renversement du potentiel), effectiveConductance_symm et effectiveResistance_symm (principe variationnel appliqué à 1-u), effectiveConductance_eq_zero_iff (sous accès à la frontière, conductance nulle ssi pôles non reliés ; indicatrice de la composante d'un pôle comme potentiel admissible d'énergie nulle). Les preuves sont des adaptations des identités électriques et variationnelles étudiées en 049 ; pas de nouvelle notion ni de planarité. Précontrôle/build/audit code 0 si le registre est installé ; confirmer le décompte par le journal utilisateur. Prochain : 052b, normalisation des potentiels géométriques et C=W/H, R=H/W pour les deux réseaux ; puis Thomson, Schur. I.5–I.8 inchangés.


#### 052b — Grandeurs effectives des pavages (I.4)
052a confirmé par journal utilisateur : 49 modules, 350 déclarations auditées, axiomes usuels, aucun avertissement nouveau, REPRISE.md 9128 caractères. B02/B07, étude 049 (B13–B15), choix approuvés en 050. Pavages/EffectiveQuantities.lean : Tiling.effectiveConductance_eq_of_network, pour un réseau compatible avec les potentiels 0,H, la divergence intérieure nulle et le flux W au pôle haut, démontre C=W/H en normalisant par H et en appliquant divergence_div et effectiveConductance_eq_of_unitPotential. Les quatre grandeurs levelEffectiveConductance/Resistance et componentEffectiveConductance/Resistance sont définies via les définitions de Network (résistance avec preuve de connexion). Les quatre théorèmes _eq donnent C=W/H et R=H/W ; levelEffectiveConductance_eq_component et levelEffectiveResistance_eq_component donnent leur égalité entre les deux réseaux. Les quatre théorèmes transpose_* échangent C et R, les deux *EffectiveConductance_mul_transpose donnent le produit 1. Pas de perfection, primitivité, intégralité, simplicité ni dualité planaire. L'égalité des grandeurs des deux réseaux n'est pas affirmée pour un quotient arbitraire. Preuve mathématique : 049 et normalisation 052a. Validation formelle : précontrôle/build/audit code 0 si le registre est installé ; confirmer le décompte par le journal utilisateur. Prochain : 053 Thomson (flots arbitraires, identité bilinéaire incidence-transposée, énergie et minimisation), puis Schur, I.5–I.8 inchangés.


#### 053 — Principe de Thomson (I.4)
052b confirmé par journal utilisateur : 50 modules, 367 déclarations auditées, axiomes usuels, deux avertissements letI dans EffectiveQuantities, REPRISE.md 9244 caractères. B13/B14, étude 049 et choix approuvés en 050. Reseaux/ThomsonPrinciple.lean : flowEnergy (somme des carrés d'un flot réel signé sur les arêtes), flowEnergy_nonneg, flowEnergy_eq_zero_iff ; Network.sum_current_mul_flow (dualité incidence-transposée), current_orthogonal_of_flow_divergence_zero, flowEnergy_eq_add_of_same_divergence, energy_le_flowEnergy_of_same_divergence, flowEnergy_eq_energy_iff (égalité ssi flot = courant du potentiel, sans hypothèse de connexité), energy_div. IsUnitFlow (divergences +1, -1 aux pôles, 0 ailleurs), unitFlow_divergence_eq, unitFlow (courant issu du potentiel normalisé divisé par la conductance, via division du potentiel), unitFlow_spec, flowEnergy_unitFlow, effectiveResistance_le_flowEnergy, flowEnergy_eq_effectiveResistance_iff. Pour cette dernière spécialisation : pôles distincts et reliés, accès de chaque sommet à la frontière. Les flots ne sont ni nécessairement positifs ni issus d'un potentiel. Pas de nouvelle structure de réseau ; énergie unitaire. Pas de généralisation aux résistances pondérées ni de théorème d'existence pour une divergence quelconque non réalisable. Preuve mathématique : terme croisé nul par dualité ; énergie du flot électrique unitaire C/C²=1/C. Validation formelle : précontrôle/build/audit code 0 si le registre est installé ; confirmer le décompte par le journal utilisateur. Prochain : réponse frontière, Schur et rapport des déterminants (054) ; I.5–I.8 inchangés.


#### 054a2 — Élimination par blocs et réponse frontière (I.4)
054a : précontrôle Lean échoué au cas scalaire (conversion matrice colonne / mulVec), deux lemmes généraux acceptés ; aucune installation. 054a2 explicite cette conversion par une égalité séparée et retire les deux instances inutilisées du premier théorème.
053 confirmé : 51 modules, 383 déclarations auditées, axiomes usuels, avertissements ThomsonPrinciple:123 (Fintype V inutilisé), 175 (ring superflu), REPRISE.md 9452 caractères. Étude 049, choix approuvés en 050, B15 (Dörfler–Bullo). Mathlib au commit verrouillé 0df444a360eaa60ab8c11dca51a86af692955474 : SchurComplement.lean, Data/Matrix/Block.lean, Determinant/Basic.lean ; fromBlocks_multiply, det_fromBlocks_zero₁₂/₂₁, det_unique, det_fromBlocks₂₂, det_submatrix_equiv_self. Pour blocs A,B,C,D et X vérifiant C+D*X=0, la réponse est A+B*X ; si D est inversible, elle vaut A-B*D⁻¹*C. Multiplier la matrice par blocs à droite par [1,0;X,1], de déterminant 1, donne [A+B*X,B;0,D]. Donc det bloc = det D * det réponse, même sans inversibilité si X existe. Reseaux/BlockResponse.lean : block_response_eq_schur, det_fromBlocks_eq_of_interior_solution, det_fromBlocks_unit_eq_of_interior_solution (frontière libre singleton Unit, intérieur éventuellement vide). Résultats sur anneau commutatif ; pas encore de spécialisation aux réseaux. Précontrôle/build/audit code 0 si ce registre est installé ; confirmer le décompte au journal. 054b : réindexage du mineur à un pôle via Unit ⊕ intérieur, puis D1=Ceff*D2 et rapports ; réponse frontière générale à compléter au besoin. I.5–I.8 inchangés.

### Extrait L393–395

#### 054b — Rapports des déterminants et grandeurs effectives (I.4)
054a2 confirmé : 52 modules, 386 déclarations auditées, axiomes usuels, aucun avertissement nouveau, REPRISE.md 9515 caractères. B07/B15 et étude 049 approuvée. Mathlib au commit verrouillé : det_submatrix_equiv_self, Fintype.sum_sum_type, Equiv.sum_comp. Réindexer le complément de {b} par Unit ⊕ complément de {a,b} ; prolonger le potentiel normalisé par zéro au pôle b et décomposer chaque ligne suivant le pôle a et l'intérieur. Appliquer le théorème scalaire 054a2 : det L_{hors b} = det L_{hors a,b} * divergence u a, même sans accessibilité si un potentiel unitaire existe. Sous accès frontière le second det est non nul : Ceff=D1/D2, puis Reff=D2/D1 sous connexion des pôles. Transport des déterminants entiers dans ℝ par map_det ; pas de division entière. Reseaux/EffectiveDeterminants.lean : splitOffBoundaryVertex, Network.reducedDet_singleton_eq_of_unitPotential, reducedDet_singleton_eq_conductance_mul, effectiveConductance_eq_det_div, effectiveResistance_eq_det_div, cast_reducedLaplacian_det, effectiveConductance_eq_int_det_div, effectiveResistance_eq_int_det_div. Résultats à deux pôles, intérieur vide admis. Pas encore d'interprétation combinatoire, ni de construction générale de la matrice de réponse de tout réseau à frontière multiple. Les choix 049 restent inchangés ; cette extension et la réciproque variationnelle de Dirichlet sont complémentaires et non nécessaires aux jalons I.5–I.7. Précontrôle/build/audit code 0 si installé ; confirmer au journal. Prochain : étude I.5, unimodularité totale des matrices d'incidence (B08), comparaison Mathlib et sources, avant formalisation.

### Extrait L455–466

#### 058a — Développement de Cauchy-Binet par fonctions
057 documentaire confirmé : 54 modules, 401 déclarations auditées (056), REPRISE.md 9307 caractères, API_DIAGNOSTIC=OK. Recherche locale Cauchy-Binet non exhaustive, aucune formule rectangulaire trouvée. Choix scientifiques de 057 explicitement approuvés par l'utilisateur. Preuve directe par développement de Leibniz (Matrix.det_apply'), Fintype.prod_sum, échange des sommes, distribution des produits ; méthodes étudiées en 057 (B17/B18), sans import externe ni copie de code externe. Pour A : Matrix m n R, B : Matrix n m R, R anneau commutatif, m,n finis, det(AB)=somme sur f:m→n de det(A.submatrix id f) * produit_i B(f i,i). Si f non injective, deux colonnes identiques, det=0. Restriction de la somme aux f injectives ; le prédicat de filtrage est muni d'une instance de décidabilité. Reseaux/CauchyBinetExpansion.lean : det_mul_eq_sum_indexFunctions, det_submatrix_eq_zero_of_not_injective, det_mul_eq_sum_injectiveIndexFunctions. Aucune hypothèse d'ordre sur les indices ni de domaine intègre. Les tailles nulles sont incluses. Précontrôle/build/audit réussis si installation documentaire ; confirmer le décompte au journal. 058b à faire : regroupement par image et permutations ; 058c Gram et applications. Formule classique par sous-ensembles non encore formalisée.


#### 058b — Cauchy-Binet par sous-ensembles
058a validée : 55 modules, 404 déclarations auditées, aucun nouvel avertissement, REPRISE.md 9555 caractères. Choix 057 approuvés. Pour chaque s : Finset n de cardinal Fintype.card m, choix d'une bijection m ≃ ↥s, puis injection de référence e_s : m → n. Toute injection f : m → n se décompose de manière unique en (s, σ), s = image f et σ permutation de m, f = e_s ∘ σ. Regroupement de toute somme à valeurs dans un monoïde commutatif additif. Pour matrices A, B sur un anneau commutatif, det(A.submatrix id (e_s ∘ σ)) = signe σ * det(A.submatrix id e_s). La somme sur σ recompose det(B.submatrix e_s id), d'où det(AB) = somme sur s de det(A.submatrix id e_s) * det(B.submatrix e_s id). Types finis quelconques, pas d'ordre sur les indices. Reseaux/CauchyBinet.lean : subsetIndexEquiv, subsetIndexMap, subsetIndexMap_injective, image_subsetIndexMap_comp_perm, sum_injectiveIndexFunctions_by_image, sum_permutedIndexFunctions, det_mul_eq_sum_indexSubsets. Pas de code externe incorporé. Précontrôle/build/audit requis avant mise à jour ; confirmer les comptes au journal. 058c : spécialisation Gram et lien avec les sous-types d'arêtes.


#### 058c — Cauchy-Binet pour les matrices de Gram
058b validée : 56 modules, 411 déclarations auditées, axiomes usuels seulement ; aucun nouvel avertissement ; REPRISE.md 9710 caractères. Pour A : Matrix m n R (anneau commutatif, types finis), appliquer Cauchy-Binet à A et Aᵀ : les deux mineurs sont transposés, donc det(AAᵀ) est la somme des carrés des mineurs de colonnes. Pour s de cardinal card m, P = A[:,e_s], Q = A[:,s] (colonnes indexées par le sous-type s). La bijection e_s réindexe la somme du produit matriciel, donc PPᵀ = QQᵀ, et det(P)^2 = det(QQᵀ). On obtient une somme de déterminants de Gram sans choix de bijection dans les termes. Reseaux/CauchyBinetGram.lean : det_mul_transpose_eq_sum_indexSubsets, minor_sq_eq_gram_subset, det_mul_transpose_eq_sum_gramSubsets. Pas de nouveau code externe. Validation au journal. 059 : restriction aux arêtes et factorisation du laplacien réduit.
##### Décision utilisateur : maintenance I.7bis
À effectuer après I.7 et avant I.8. Corriger les causes des avertissements (sans désactiver les linters), préserver énoncés et interfaces autant que possible, recompiler modules et dépendants, audit intégral, vérifier absence d'avertissements de nos sources. 058b : 13 messages, 11 emplacements, 6 fichiers : IntersectionGraph:76 (letI), ReducedLaplacian:66 (instance inutilisée), DeterminantDivisibility:34 (ring), ComponentDeterminant:33,34,46,47 (letI), EffectiveQuantities:105,106 (letI), ThomsonPrinciple:123,175 (instance et ring). Relever l'inventaire réel à I.7bis, sans changer Lean/Mathlib ni nettoyer le cache partagé. Les avertissements ne sont pas des échecs de preuve. I.8 reste le bilan critique et l'examen de l'intérêt d'une nouvelle conversation.

### Extrait L478–495

#### 059 — Réseaux restreints et déterminants de Gram réduits
058c validée : 57 modules, 414 déclarations, axiomes usuels uniquement, aucun nouvel avertissement ; REPRISE.md 9472 caractères. I.7bis reste programmée après I.7. Dans Reseaux/RestrictedNetworks.lean : restrictEdges conserve V et remplace E par le sous-type d'un Finset S ; incidence_restrictEdges sélectionne les colonnes ; reducedIncidence supprime les lignes frontière ; reducedIncidence_restrictEdges commute avec la restriction. reducedLaplacian_eq_reducedIncidence_gram : L_B = A_B A_Bᵀ ; reducedLaplacian_restrictEdges_eq_gram : le Gram des colonnes S est L_B(G|S). reducedIncidence_isTotallyUnimodular par extraction des lignes (056). reducedLaplacian_restrictEdges_det_eq_minor_sq : si |S|=card(V hors B), det L_B(G|S) est le carré du mineur énuméré (058c). reducedLaplacian_det_eq_sum_restrictEdges : det L_B(G) = somme des det L_B(G|S) sur ces S (Cauchy-Binet Gram). Pas de connexité nécessaire ; anneau commutatif pour les det, anneau pour les identités matricielles. Sommets isolés et arêtes parallèles préservés. Validation formelle au journal. 060 : caractériser det de chaque terme (0 ou 1), accès à B et dénombrement, avec réciproque de non-singularité par indicatrice de composante sans racine.


#### 060–060a — Non-singularité et dénombrement des sélections enracinées
060 : précontrôle Lean en échec sur l’égalité des valeurs nulles après restriction au sous-type intérieur (ligne 68) ; aucun module installé. 060a : ajout de rfl après réécriture, sans changement des énoncés. 059 validée : 58 modules, 423 déclarations, axiomes usuels seulement ; aucun nouvel avertissement ; REPRISE.md 9650 caractères. Dans Reseaux/RootedSelections.lean : ReachesBoundary signifie que chaque sommet atteint B. Si un sommet n'atteint pas B, u=0 sur les sommets atteignant B et 1 ailleurs ; u est constant le long des arêtes et nul sur B. Aᵀu=0, Lu=0 ; z=u restreint à l'intérieur est non nul, L_B z=0. Par symétrie on obtient un noyau à gauche entier et det L_B=0. reducedLaplacian_int_det_ne_zero_iff combine cette réciproque avec 047. Pour |S|=card(V hors B), 059 et TU impliquent det L_B(G|S) ∈ {0,1}, égal à l'indicatrice d'accès à B. Cauchy-Binet donne reducedLaplacian_det_eq_card_rootedEdgeSelections : det L_B(G) est le cardinal (cast entier) des sélections de cardinal intérieur assurant l'accès à B. Aucun ordre ni connexité globale nécessaires ; boucles et arêtes parallèles conservées dans le modèle. Validation Lean au journal. 061 : équivalence combinatoire avec ponts et racine unique par composante, puis arbres/forêts et rapports effectifs. Ne pas confondre ce dénombrement intermédiaire avec cette équivalence encore ouverte. I.7bis reste demandée après I.7 et avant I.8.


#### 061a2 — Caractérisation structurelle des forêts couvrantes enracinées
060a validée : 59 modules, 430 déclarations auditées, axiomes usuels seulement, deux nouveaux avertissements unnecessarySeqFocus (RootedSelections:53,70), REPRISE.md 9670 caractères. 060 avait échoué au précontrôle ; aucun module non validé installé. I.7bis : 15 messages sur 13 emplacements, 7 fichiers à ce stade ; réinventorier au moment de la maintenance.
061a avait échoué au précontrôle (projection Subtype.val ambiguë dans la preuve d’injectivité) ; aucun module non validé installé. 061a2 précise le type de la projection, sans changer les énoncés. Preuve de 061a2, choix 057 approuvé : symétrie des chemins et transfert d'accessibilité lorsqu'on remplace chaque arête par un chemin ; restriction monotone. Par 060a, accès de B implique det non nul donc existence d'une sélection S de cardinal intérieur k et accès de B. Ainsi card E ≥ k. Définition structurelle IsRootedForest : accès de B, deux racines reliées sont égales, et chaque arête e est un pont (extrémités non reliées dans la restriction à univ.erase e). Si card E = k et accès, retirer une racine reliée à une autre conserve l'accès mais augmente k strictement (injection stricte des sous-types intérieurs) ; retirer une arête non pont conserve l'accès mais diminue card E. Contradictions. Réciproque : dans une forêt, prendre la sélection S de cardinal k ; si e manque à S, ses deux extrémités atteignent dans S des racines nécessairement égales, car reliées dans G par e et ces chemins. Donc les extrémités restent reliées après suppression de e, contradiction. S=E et card E=k. Aucun ordre ni absence de boucles/arêtes parallèles supposés ; ces dernières ne peuvent appartenir à une forêt si elles créent un cycle. Le prédicat de forêt ne dépend pas du déterminant ; la démonstration de l'équivalence réutilise le dénombrement algébrique déjà validé. 061b : dénombrement explicite des forêts et interprétation des rapports effectifs. Validation du nouveau module au journal.


#### 061b3 — Dénombrement structurel, Kirchhoff et grandeurs effectives
061b : précontrôle échoué sur le dernier rapport (simp a réécrit le mineur singleton avec le théorème général) ; aucune installation. 061b2 : règles de simplification spécialisées aux frontières {b} et {a,b}, dix déclarations sans sorryAx, mais précontrôle échoué sur la position syntaxique de omit ; aucune installation. 061b3 : retrait de cette instruction omit, conservation du correctif mathématique de 061b2 ; avertissements de style reportés à I.7bis.
061a2 validée : 60 modules, 438 déclarations, axiomes usuels seulement, aucun nouvel avertissement ; REPRISE.md 9774 caractères. I.7bis : 15 messages d'avertissement sur 13 emplacements, 7 fichiers ; réinventorier au moment de la maintenance.
Choix de 057 approuvé : définir rootedSpanningForests par filtrage du powerset de toutes les arêtes, avec IsRootedForest (ponts et exactement une racine par composante), sans déterminant ni condition de cardinalité dans la définition. L'équivalence 061a2 identifie cette famille à rootedEdgeSelections (060a) par oubli du certificat de cardinalité ; bijection et égalité des cardinaux. D'où det L_B entier = nombre des forêts couvrantes enracinées pour toute frontière, sans hypothèse de connexité, en conservant les indices des arêtes. Frontière singleton : spanningTrees, caractérisation par accès à la racine et ponts, indépendance du choix de racine. Kirchhoff : det L_{b} = nombre d'arbres couvrants. Frontière {a,b} avec a≠b : forêts à deux composantes séparant les pôles. Par 054b, C = tau/F et R = F/tau (divisions réelles ; accès à la frontière pour C, connexion des pôles en plus pour R). Les applications aux pavages découlent de 052b ; l'énoncé spécialisé des rapports pour pavages n'est pas ajouté ici. Validation Lean à confirmer par le journal. I.7 : majorer le cardinal des forêts par celui du powerset, combiner avec 048a2–048b pour les dimensions primitives, puis finitude des pavages intégraux bornés et des classes à ordre fixé. Étude préalable et contrôle des interfaces nécessaires. I.7bis demandé par utilisateur puis I.8 bilan et examen de l'intérêt d'une nouvelle conversation.

### Extrait L521–529

#### 063 — Bornes générales des déterminants réduits
062 terminé : diagnostic API OK, REPRISE.md 9607 caractères ; utilisateur approuve explicitement tous les choix de 062 (voie par déterminants, borne binomiale, tous pavages, encodage injectif sans canonisation, Fomin/Perrier différés). Dernier audit confirmé 061b3 : 61 modules, 448 déclarations, 16 avertissements.
DeterminantBounds.lean : pour m=card E, k=card intérieur, rootedSpanningForests ⊆ powersetCard k univ (061a2), cardinal ≤ choose(m,k) ≤ 2^m par inclusion dans powerset. Identité 061b3 donne det entier non négatif, det>0 ssi accès à B (060a), natAbs=card des forêts. Bornes binomiale et exponentielle en ℕ (natAbs) et ℤ. Aucun besoin de connexité, planéité, perfection, simplicité, ni hypothèse sur m,k. Le lemme choose_le_two_pow est général, démontré par comptage des parties de Fin m. Audit à confirmer au journal. Suite 064 : appliquer aux deux réseaux et transposés, divisibilité 048a2/048b, intégralité et Bounds. 065 : finitude par code fini. I.7bis puis I.8 inchangés.


#### 064 — Bornes des dimensions et coordonnées primitives
Journal 063 confirmé : 62 modules, 459 déclarations auditées, axiomes usuels, 16 avertissements inchangés, REPRISE.md 9744 caractères. Choix 062 approuvés.
Pavages/PrimitiveBounds.lean : application des bornes de 063 aux deux réseaux (arêtes Fin n), natAbs des déterminants ≤ 2^n pour tout pavage. En combinant divisibilité et non-nullité (048a2/048b), H primitif ≤ chaque natAbs, W ≤ les déterminants transposés. Passage de l'intégralité ℤ à des témoins ℕ via non-négativité ; dimensions et côtés dans [1,2^n], coordonnées dans [0,2^n]. exists_bounded_nat_data fournit simultanément les dimensions naturelles et, pour chaque pièce, ses trois données naturelles avec les bornes inclusives, en vue du code fini de 065. Les bornes binomiales générales restent disponibles via 063 ; pas d'énoncé spécialisé supplémentaire sur le nombre de sommets. Pas de perfection, simplicité, planarité ou recherche exhaustive. Audit 064 à confirmer par le journal utilisateur. 065 : injection des représentants primitifs indexés vers un code fini puis surjection vers les classes d'ordre fixé et borne de cardinal. I.7bis puis I.8 inchangés.

### Extrait L540–542

#### 065 — Finitude à ordre fixé
064 validée : 63 modules, 470 déclarations auditées, axiomes usuels, 17 avertissements, REPRISE.md 9726 caractères. Choix 062 approuvés. Pavages/TilingFiniteness.lean : représentants primitifs indexés de dimensions variables et ordre fixé, code borné par Fin (2^n+1), existence du code par 064, choix non calculable et injectivité (les dimensions et les données de chaque carré déterminent le pavage, irrélevance des preuves). Application vers le quotient existant, surjective par normalisation primitive (Equivalence). Finitude des deux types ; cardinal du code = (2^n+1)^(3*n+2), majoration du cardinal naturel des représentants et des classes. Aucun choix canonique, aucun algorithme d'énumération, aucune perfection/simplicité requise. Audit 065 à confirmer au journal. Ensuite I.7bis : corriger tous les avertissements propres sans désactiver les linters ; conserver autant que possible les interfaces et auditer les dépendants. I.8 bilan critique et examen du changement de conversation.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L305 : 046 — Orientation algébrique approuvée, premier module
- L311 : 047 — Multiplicateur entier de Dirichlet (I.2)
- L317 : 048a — Dimensions primitives et déterminants (I.3, première partie)
- L323 : 048b — Déterminants des composantes et PGCD (I.3, seconde partie)
- L329 : 049 — Bilan I.3 et étude scientifique I.4
- L339 : 050 — Principe de Dirichlet (I.4, première partie)
- L353 : 051 — Existence réelle et grandeurs effectives (I.4)
- L361 : 052a — Propriétés générales des grandeurs effectives (I.4)
- L365 : 052b — Grandeurs effectives des pavages (I.4)
- L369 : 053 — Principe de Thomson (I.4)
- L373 : 054a2 — Élimination par blocs et réponse frontière (I.4)
- L393 : 054b — Rapports des déterminants et grandeurs effectives (I.4)
- L413 : 055 — Bilan I.4 et étude scientifique I.5
- L436 : 056 — Unimodularité totale (I.5)
- L440 : 057 — Bilan I.5 et préparation I.6
- L455 : 058a — Développement de Cauchy-Binet par fonctions
- L459 : 058b — Cauchy-Binet par sous-ensembles
- L463 : 058c — Cauchy-Binet pour les matrices de Gram
- L478 : 059 — Réseaux restreints et déterminants de Gram réduits
- L482 : 060–060a — Non-singularité et dénombrement des sélections enracinées
- L486 : 061a2 — Caractérisation structurelle des forêts couvrantes enracinées
- L491 : 061b3 — Dénombrement structurel, Kirchhoff et grandeurs effectives
- L507 : 062 — Bilan I.6 et étude de I.7
- L521 : 063 — Bornes générales des déterminants réduits
- L526 : 064 — Bornes des dimensions et coordonnées primitives
- L540 : 065 — Finitude à ordre fixé
- L552 : 066a — I.7bis, nettoyage des preuves
- L556 : 066b — I.7bis, instances de section et clôture de la maintenance
- L560 : 067 — Bilan critique de l'orientation algébrique et transition

## VIII.1 (140c validé) et VIII.2 (141d validé)
Familles élémentaires : `Reseaux.ElementaryTwoPole`, `Reseaux.ElementarySeries`, voir [ETUDE-140](../ETUDES/ETUDE-140.md). Validé 141d : `Reseaux.IntegerCertificates`, certification des calculs entiers par les définitions générales ; déterminants réduits et dénombrements exacts du 32×33, voir [ETUDE-141](../ETUDES/ETUDE-141.md).

## VIII.3 — validé en 142b
Mineurs du 112×112 de tailles 9,10,11,12 : quatre déterminants 37 632 ; comptes après complétion 75 264. Utilisation validée de `eval_det` (Bird, module Mathlib au commit verrouillé effectivement consulté) après identification par coefficients des matrices littérales. Pas de calcul cofacteurs factoriel pour ces matrices. Voir ETUDE-142. Aucune validation Lean anticipée.

Validation globale 142b confirmée.

## VIII.5 — validé en 144a
PGCD des côtés de la famille large : 1 ou 3 pour n>0 ; primitivité ssi n%3≠1. Mineurs du 130×79 : 130 et 79, inversés dans le dual. Voir ETUDE-144.

## IX.E.1 — validé en 147b
Facteur k=PGCD des arbres et forêts ; pour représentation primitive compatible et connexe, t=mw et f=mh. Dénominateurs des côtés normalisés ; distinction des réseaux de niveaux et de composantes. Voir ETUDE-146.

## IX.E.2 — validé en 147b
Plus petits multiplicateurs positifs des potentiels tension unitaire H, courant unitaire W, pour pavage primitif ; solution entière de la source multipliée exactement aux multiples de W. Voir ETUDE-147.

## IX.E.3 — validé en 148b
Ordre de la classe polaire w, cardinal critique τ, index du sous-groupe cyclique m=τ/w dans le réseau de niveaux primitif. Relation k=m PGCD(w,h). Pas d'identification structurelle avec le conoyau réduit aux deux pôles ni avec un produit direct.

## IX.E.4 — validé en 149
Interprétation de m étendue aux présentations compatibles et aux composantes ; ordre w et index m donnent τ=mw, F=mh, k=m PGCD(w,h). Six exemples orientés certifient les trois indices distincts. Génération polaire ssi index 1. Pas de classification Smith.

## IX.E.5 — validé en 150a
Smith certifié : LA R = diag(d) avec inverses entiers explicites de L,R ; transformation de coordonnées suivie de réduction mod d, surjective de noyau im(A). Équivalence Z-linéaire induite. Les témoins positifs ordonnés sont calculés pour les six matrices réduites originales. Pas de théorème général d'existence/indépendance de Smith.

## IX.E.6 — validé en 151a
Invariance du quotient par une classe distinguée lorsque l'image de la mise à jour est contenue dans le sous-module engendré par le vecteur source. Application à la complétion polaire : index identique et ordre w+h pour une présentation primitive. Coordonnées Smith calculées du vecteur source après transformation gauche et réduction.

## IX.E.7 — validé en 152d
Échange intégral des réseaux de cycles et de coupures sous dualité d'incidence. Identification du conoyau de Gram, changement d'ancrage et équivalence Z-linéaire des groupes critiques duaux connexes. Voir ETUDE-152.

## IX.G.1 — validé en 154
L'équivalence de 152d envoie la classe d'un vecteur d'arêtes sur sa divergence entière ancrée modulo le laplacien réduit. La classe d'une arête est la différence des sources de ses extrémités.

## IX.G.2–4 — validé en 155b
Conservation de la classe d'arête par la dualité d'incidence, conservation des sous-modules polaires, équivalence des quotients. Mise à jour inverse du laplacien et composition des équivalences des réseaux complétés et originaux.

## IX.G.5 — validé en 156
Certificats de structures des quotients polaires par réduction de coordonnée : ZMod 2, 336, 1 pour les trois exemples dans les deux orientations ; preuve de passage au quotient et surjectivité avec cardinal exact.

## IX.G.6 — validé en 157
Transport marqué par égalité entière du laplacien, invariance du quotient sous permutation et réorientation des arêtes et sous échange des pôles ; formule de changement du sol.

## IX.G.7 — validé en 158a
Quotient d'un conoyau entier par la classe d'un vecteur de base : équivalence linéaire entière avec le conoyau de la matrice privée de cette ligne. Application au quotient polaire ; réindexation marquée des sommets.

## IX.H.1 — validé en 164a (163)
Rang d'incidence d'une restriction = |V|−nombre de composantes, indépendant du corps. Borne, monotonie, sous-modularité, nullité et espaces de cycles, axiomes de familles indépendantes (hérédité, augmentation). Voir ETUDE-163.

## IX.H.1 — validé en 164a (164)
Existence et extension des bases de familles, maximalité, rang et conservation d’accessibilité, caractérisation des indépendants par forêts et des bases par forêts couvrantes. Étude 164.

## IX.H.2 — validé en 165d
Suppression et contraction sur indices, transport des chemins, équivalence de potentiels, identité de rang de contraction et famille des bases égale aux arbres sous connexité. Étude 165.

## IX.H.3–4 — validé en 166a
Polynôme de Tutte par les rangs, décomposition selon une arête, transport des sous-ensembles sur indices de mineurs, spécialisation bases-arbres. Étude 166.

## IX.H.5–6 — validé en 168a
Rangs duaux et échange des variables de Tutte par complémentation ; comptages polaires et rapports électriques à partir des mineurs, échange croisé sous dualité. Étude 167.

## IX.H.7 — validé en 168a
Spécialisations exactes de Tutte dans les trois exemples : valeurs polaires (1,1), valeurs (2,2), dualité bivariée, conductance.

## IX.I.1 — validation ciblée 171a
39 déclarations : sources signées, coefficients croisés sur corps, transpedances entières, réciprocité, inversion et composition des couples, formule des quatre diagonales, relation par Cramer et changement de coefficients. Sous connexité, indépendance du sol en Q/R/Z, potentiel de divergence prescrite, identification avec courant unitaire et résistance effective. Diagonale entière = nombre de forêts à deux racines pour pôles distincts ; transpedance = nombre d'arbres fois coefficient rationnel/réel (via changement de coefficients). Voir [étude 171](../ETUDES/ETUDE-171.md) et module TransferCoefficients. Compilation ciblée et axiomes usuels contrôlés, audit global différé.

## IX.I.1–2 — validation ciblée 172b ; candidat 173
47 déclarations du lot 172 compilées et contrôlées : formes, positivité, transpedances, rang un, adjonction/suppression, divisibilité. Candidat 173 : transformation par contraction et loi quantitative de Rayleigh (de Jong–Shokrieh 2022, th. 8.2, spécialisation aux couples, étude 173).

## IX.I.2 — 173a validé ciblé ; IX.I.2–3, candidat 174
Neuf déclarations de contraction/Rayleigh validées ciblées. Complément candidat : comptages des mineurs, transformations entières, réduction comme PGCD des courants et divisibilité des dimensions complètes.

## IX.I.3 — 174a validé partiellement ; candidat 175
CurrentReduction, 10 déclarations validées ciblées (PGCD, positivité, normalisation, divisibilité des deux dimensions). 174b : correctif syntaxique de la contraction entière, à valider. Candidat 175 : caractérisation des dénominateurs et identification réduction/index polaire, relations aux dimensions primitives.

## IX.I.4 — candidat 176
174b et 175 validés ciblés (15 déclarations). Candidat 176 : B02 6.12–6.15, k|m², gcd(w,h)|m, côté réduit carré divisant m, irréductibilité équivalente à k=1 ; somme H+V première impliquant m=1, non perfection à elle seule. Interfaces aux pavages primitifs. Voir étude 176. 6.16, 6.20–6.21 (perfection) restent ouverts.

## IX.I.4 — validation ciblée 176, candidat 177
176 : 10 déclarations validées ciblées. 177 : B02 (6.11) qualifié, (6.17), invariance des transpedances de source polaire et arithmétique finale de (6.16). Borne stricte et structure des imperfections non triviales à établir.

## IX.I.4 — validation ciblée 177a, candidat 178
177 : 8 déclarations validées ciblées. 178 : estimation stricte de transfert sous hypothèse intermédiaire de troisième arête dans la coupure, par bilan de seuil et positivité des contributions ; choix de la différence positive par la forme bilinéaire. Lien avec l'exclusion des imperfections triviales restant à établir.

## IX.I.4 — 178 : build et axiomes réussis, correctif 178a ; candidat 179
178 : 5 déclarations, un avertissement de variable de section ; correctif ciblé à valider. Candidat 179 : exclusion structurelle des coupures triviales, borne puis inégalité de PGCD de B02 (6.19) pour une adjonction, courants signés égaux. Voir étude 179.

## IX.I.4 — validation ciblée 178a/179, candidat 180
178a/179 : 16 déclarations validées ciblées. 180 : répétition de l'adjonction, réduction issue d'une imperfection non triviale (6.16), injectivité des magnitudes actives (6.20 et 6.21 qualifié). Orientation et coupures invariantes. Passage géométrique à examiner.

## IX.I.4 — 180a, correctif 180b, candidat 181
180a : 7 déclarations validées ciblées, 5 autres compilées avec axiomes usuels (avertissements de binders, correctif 180b). B02 6.16, 6.20 et 6.21 qualifié compilés. 181 : injectivité électrique effective et perfection des pavages reconstruits ou présentés par réseau compatible. Audit global différé.

## IX.I — validation ciblée 180b, 181a partiel, candidat 182
180b : 5 validées ciblées, 181a : 2 validées ciblées ; correctif 181b sur la dernière preuve géométrique. Candidat 182 : unicité du multiplicateur primitif, interface compatible générique, tests élémentaires exacts de l'étude 170. Clôture conditionnée au bilan et à l'audit global.

## IX.I — état global validé 182c
181b : 3 déclarations (perfection géométrique) ; 182 : 1 (présentation
compatible), 182b : 1 (unicité de normalisation), 182c : 7 (certificats
élémentaires). Toutes validées sans avertissement. 180 noms supplémentaires
depuis 169 ; build et audit globaux réussis, contrôle consolidé temp/controle134-966pgnbx/rapport.json.
Les titres candidats antérieurs constituent la chronologie des études,
non des travaux ouverts. [Bilan 183](../BILANS/BILAN-183.md).

## IX.J.1 — validation consolidée B-003 (185)

Sur anneau commutatif, L_c=B diag(c) Bᵀ ; coefficients, symétrie, sommes
nulles, linéarité, transport, boucles/réorientation et réduction. Sur R :
I_c=c∇p, BI_c=L_cp ; Ohm, loi des mailles, Green, énergie, noyau par
composantes pour c>0. Laplacien réduit positif défini/inversible exactement
sous accès à la frontière (c>0), Dirichlet et Thomson avec égalités et
unicité sous hypothèses. Courant orthogonal à ker B pour la forme résistive
à divergence donnée, existence pour source équilibrée sous connexité
à la masse. Conductance, résistance (pôles reliés), minima, symétrie,
homogénéité et monotonie de Rayleigh à pondérations positives.
Z(s,t)=t_gᵀ L_(c,g)⁻¹ s_g, convention injection puis mesure ; réciprocité,
indépendance du sol et énergies sous conditions d'interprétation.
Y_(f,e)=c_f Z(e,f), réciprocité pondérée. Spécialisation c=1, réorientation
et transport rationnel–réel, exemples exacts.
17 définitions et 199 théorèmes nouveaux, 58 objectifs validés.
[Correspondances Lean](../ETUDES/ETUDE-185-INTEGRATION.md) ;
[bilan](../BILANS/BILAN-185.md). IX.J.2–4 différées.

## IX.J.2 — intégration 187

Cauchy–Binet pondéré, développement diagonal par mineurs principaux, théorèmes pondérés matrice-arbre et matrice-forêt. Polynômes multivariés des arbres, forêts et bases graphiques : coefficients exacts, multiaffinité, degrés des monômes présents, suppression-contraction et transports vers les vrais mineurs. Polynôme conjoint arêtes-racines et coefficients déterminantaux selon le nombre de racines. Les mineurs non principaux généraux restent hors du périmètre acquis.

Voir [registre exhaustif](../ETUDES/ETUDE-187-INTEGRATION.md) et [bilan 187](../BILANS/BILAN-187.md). P3 approuvée.

## IX.J.3 — lot 189 certifié, P3 acquise

- Cauchy-Binet mixte pondéré et développement complémentaire signé sur anneau commutatif.
- Annulation et valeurs unitaires des mineurs d’incidence forestiers ; produit signé associé à la correspondance des racines.
- Théorème général des mineurs quelconques : `Network.weightedAllMinorsMatrixTree` et `Network.weightedAllMinorsMatrixTree_fin`.
- Compatibilité avec les mineurs principaux, réorientation, échange des racines et spécialisations entières.
- Cofacteurs forestiers : `Network.groundedCofactor_eq_doubleRootedForestSum`.
- Inverse totalisé et critère d’inversibilité : `Network.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum` et `Network.weightedReducedLaplacian_singleton_isUnit_iff_spanningTreeSum`.
- Formes de transfert, sommes signées de séparation indépendantes de l’ancrage et rapports de résistance sous les hypothèses requises.
- Certificats exacts à une arête, à racine commune, K4 et cas limites ; distinction entre calculs directs et spécialisations.

Voir le [registre exhaustif 189](../ETUDES/ETUDE-189-INTEGRATION.md), notamment les sections 4 et 5 pour les hypothèses et la nature des certificats.

## Relations scientifiques de référence E7

Synthèse transversale des acquisitions validées en 185, 187 et 189 ; les signatures Lean font foi.

- **Unitaire et pondéré (185).** `Network.weightedLaplacian_one` et `Network.weightedReducedLaplacian_one` ([WeightedLaplacian](../../Reseaux/WeightedLaplacian.lean)) restituent les laplaciens unitaires pour des poids égaux à 1. `Network.weightedSourceTransfer_one` ([WeightedCompatibility](../../Reseaux/WeightedCompatibility.lean)) restitue le transfert unitaire.
- **Transferts particuliers et généraux (185–189).** `Network.weightedSourceTransfer_pairSource_eq_groundedElementaryTransfer` ([GroundedForestTransfer](../../Reseaux/GroundedForestTransfer.lean)) spécialise le transfert général réel aux sources par paires. `Network.weightedSourceTransfer_eq_gradient_pairing` ([WeightedTransferForms](../../Reseaux/WeightedTransferForms.lean)) donne le couplage énergétique sous positivité stricte, accès à la masse et somme nulle de la source injectée.
- **Arbres et forêts enracinées (187).** `Network.weightedSpanningTreeSum_eq_rootedForestSum` identifie les arbres au cas singleton ; `Network.weightedRootedForestSum_one` restitue le dénombrement unitaire ([WeightedForestEnumeration](../../Reseaux/WeightedForestEnumeration.lean)). `Network.weightedReducedLaplacian_det_eq_rootedForestSum` établit la formule déterminant-forêts ([WeightedMatrixTree](../../Reseaux/WeightedMatrixTree.lean)).
- **Polynômes de bases et d’arbres (187).** `Network.basisPolynomial_univ_eq_spanningTreePolynomial` identifie les deux polynômes lorsque tous les sommets atteignent la racine ([BasisPolynomial](../../Graphes/BasisPolynomial.lean)). `Network.spanningTreePolynomial_eval₂` restitue la somme pondérée par évaluation ([ForestPolynomials](../../Reseaux/ForestPolynomials.lean)).
- **Forêts doublement enracinées et séparatrices (189).** `Network.isDoubleRootedForest_pair_iff_separation` caractérise la séparation des racines relativement à la masse dans une forêt couvrante à deux composantes ([TwoComponentForestSeparation](../../Reseaux/TwoComponentForestSeparation.lean)). `Network.groundedElementaryTransferNumerator_eq_separatingForestSum` exprime le numérateur diagonal comme somme des poids des forêts séparatrices ([TwoComponentForestTransfer](../../Reseaux/TwoComponentForestTransfer.lean)).
- **Mineurs principaux et quelconques (189).** `Network.weightedAllMinorsMatrixTree` et `Network.weightedAllMinorsMatrixTree_fin` donnent la formule signée de Chaiken sur un anneau commutatif, pour des sommets indexés par Fin n et des ensembles de racines de même cardinal ([WeightedAllMinorsMatrixTree](../../Reseaux/WeightedAllMinorsMatrixTree.lean)). `Network.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors` restitue le cas principal ([WeightedAllMinorsCompatibility](../../Reseaux/WeightedAllMinorsCompatibility.lean)).

### Inverses et interprétation électrique

Dans [GroundedForestInverse](../../Reseaux/GroundedForestInverse.lean), `Network.groundedCofactor_eq_doubleRootedForestSum` exprime les cofacteurs par les forêts doublement enracinées. `Network.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum` utilise les inverses totalisés, sans supposer leur inversibilité effective. Celle-ci est caractérisée séparément par `Network.weightedReducedLaplacian_singleton_isUnit_iff_spanningTreeSum`.

Dans [TwoComponentForestTransfer](../../Reseaux/TwoComponentForestTransfer.lean), `Network.weightedEffectiveResistance_eq_separatingForestRatio` établit le quotient forêt/arbre pour les conductances réelles strictement positives, les pôles distincts et tous les sommets reliés au pôle de référence. Ces hypothèses physiques ne sont pas imposées au théorème algébrique général de Chaiken.

Les interfaces scientifiques fondées sur Mathlib sont présentées dans [Fondations](Fondations.md). Voir également le [registre scientifique](../../THEOREMES.md) et le [registre exhaustif 189](../ETUDES/ETUDE-189-INTEGRATION.md).

## IX.J.4 — Théorème de transfert de courant de Burton–Pemantle — lot 190

Intégration scientifique certifiée ; P3 acquise le 19 décembre 2026.

### Résultats électriques et combinatoires

| Module | Déclarations | Apports |
|---|---:|---|
| `Reseaux.TransferMatrices` | 16 | Matrices Z et Y, coefficients, réciprocité, indépendance du sommet de référence et réorientation. |
| `Reseaux.CurrentTransferProjection` | 8 | Projection de courant, noyau cyclique, image des coupures pondérées et orthogonalité résistive. |
| `Reseaux.SymmetricTransferProjection` | 11 | Matrice P, symétrie, idempotence, image symétrisée et spécialisation unitaire. |
| `Reseaux.TransferPolynomial` | 7 | Perturbation multiplicative du laplacien réduit et identité polynomiale des sommes pondérées. |
| `Reseaux.TransferCurrentTheorem` | 7 | Extraction des coefficients et théorème principal de Burton–Pemantle. |
| `Reseaux.TransferMinorSpecializations` | 13 | Mineurs potentiels et symétrisés, conductances unitaires, résistance effective et invariance signée. |
| `Reseaux.IntegralTransferMinors` | 7 | Numérateur adjugé entier et identité uniforme de dénombrement. |
| `Reseaux.TransferMinorConsequences` | 16 | Positivité, bornes, dépendance graphique, boucles, ponts, corrélation négative par paire et trace de Foster. |
| `Reseaux.MixedTransferMinors` | 12 | Prescriptions mixtes, inclusion-exclusion et déterminants d’exclusion. |

### Certificats scientifiques exacts

| Module | Déclarations | Apports |
|---|---:|---|
| `Exemples.TransferSeries` | 3 | Matrice de transfert courant identité pour le réseau en série. |
| `Exemples.TransferMixed` | 10 | Matrices potentielle, courante non symétrique et symétrisée, avec vérification de mineurs. |
| `Exemples.TransferTriangle` | 27 | Dénombrements exacts, conductances unitaires et symboliques, mineurs et prescriptions mixtes. |

Ces douze modules totalisent 137 déclarations auditées, dont 11 définitions et 126 théorèmes. Les certificats dépendent des résultats généraux et ne constituent pas des hypothèses de leurs démonstrations.

### Distinctions et portée des résultats

Avec C la matrice diagonale des conductances et D celle de leurs racines carrées réelles, les relations Y = CZ et P = DZD distinguent les trois matrices. Sous les hypothèses appropriées, Y projette sur les coupures pondérées par C et P sur les coupures pondérées par D. La relation YD = DP ne requiert pas à elle seule l’inversibilité de D.

La preuve principale utilise une perturbation polynomiale multivariée suivie d’une extraction de coefficients. Les spécialisations normalisées conservent leurs hypothèses d’inversibilité et, pour leur interprétation probabiliste, les conditions de signe et de normalisation nécessaires.

La spécialisation entière formalise l’identité uniforme tau * det(N[S,S]) = tau^|S| * tau_S, avec N le numérateur adjugé, tau le nombre total d’arbres couvrants et tau_S le nombre d’arbres contenant S. Les formes simplifiées pour S non vide et tau non nul en découlent ; elles ne sont pas revendiquées comme des déclarations autonomes supplémentaires.

La formule mixte utilise le déterminant signé de la restriction de Y à la réunion des arêtes prescrites et interdites, après soustraction de la diagonale indicatrice des arêtes interdites. La corrélation négative établie porte sur deux arêtes distinctes. L’identité algébrique du produit des coefficients réciproques est distinguée de sa non-négativité sous les hypothèses de signe.

Les fondations génériques sont présentées dans [Fondations](Fondations.md). Voir également le [registre exhaustif 190](../ETUDES/ETUDE-190-INTEGRATION.md) et le [bilan 190](../BILANS/BILAN-190.md).

## IX.K.2 — Lot 192 — Mission020

Circuits et cocircuits signés, décompositions conformes des réseaux entiers graphiques, invariants métriques et indécomposabilité. Distinction entre coupures minimales et connectivité par arêtes ; facteurs non nuls ; partitions séparatrices de circuits. Voir le [registre 192](../ETUDES/ETUDE-192-INTEGRATION.md). P3 acquise le 22 décembre 2026.
