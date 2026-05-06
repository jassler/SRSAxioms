createAxiom <- function(name, shortName, shortDesc, description, test, apply, imposesR = FALSE) {
  list(
    name = name,
    shortName = shortName,
    description = description,
    shortDesc = shortDesc,
    test = test,
    apply = apply,
    imposesR = imposesR
  )
}

axDesirability <- createAxiom(
  'Desirability', 'Des',
  r'{$$\begin{aligned}
  i I_d^$PR j &\Rightarrow i I($PR) j\\[5pt]
  i P_d^$PR j &\Rightarrow i P($PR) j
\end{aligned}$$}',
r'{Let \(i, j \in $VALS\). A solution \(R\) satisfies the <em>desirability</em> property if
  $$i I_d^$PR j \Rightarrow i I($PR) j\ \text{ and }\ i P_d^$PR j \Rightarrow i P($PR) j$$ for any \($PR \in $A\), where
  $$i R_d^{$PR} j \Leftrightarrow S \cup \{i\} $PR S \cup \{j\} \text{ for all } S \subseteq $VALS \setminus \{i,j\}$$}',
test = function(pr, i, j) { if(is.numeric(pr$elements)) i <- as.numeric(i); if(is.numeric(pr$elements)) j <- as.numeric(j); c(dominates(pr, i, j), dominates(pr, j, i)) },
apply = NULL,
imposesR = TRUE
)

caApply <- function(pr, i, j, bijection = list()) {
  eqs <- pr$eqs
  {
    domain <- sapply(bijection, paste, collapse = '')
    dupl <- which(duplicated(domain))
    if(length(dupl) > 0) {
      stop(paste0('For the bijective function, there are some S != T where pi(S) = pi(T). Please check: ', domain[dupl] |> unique() |> paste(collapse = ', ')))
    }
    if(!all(domain %in% names(bijection)) || !all(names(bijection) %in% domain)) {
      stop('Bijective function not bijective (there might be some invalid elements), please ensure all mappings are valid.')
    }
    alls <- paste(c(names(bijection), unlist(bijection)), collapse = '') |> strsplit('') |> unlist() |> sort() |> unique()
    if(i %in% alls) {
      stop('i must not appear in bijective function')
    }
    if(j %in% alls) {
      stop('j must not appear in bijective function')
    }
    notApp <- setdiff(alls, pr$elements)
    if(length(notApp) > 0) {
      stop(paste0('Some elements are not in pr: ', paste(notApp, collapse = ', ')))
    }
  }
  for(l in seq_along(eqs)) {
    for(m in seq_along(eqs[[l]])) {
      S <- eqs[[l]][[m]]
      if(i %in% S && !(j %in% S)) {
        piS <- bijection[[paste(setdiff(S,i),collapse='')]]
        if(!is.null(piS)) {
          eqs[[l]][[m]] <- sort(c(i, piS))
        }
      }
    }
  }
  PowerRelation(eqs)
}

axCoalitionAnonymity <- createAxiom(
  'Coalitional Anonymity', 'CA',
  r'{$$\begin{aligned}
  S \cup \{i\} \succsim T \cup \{j\}\ &\Leftrightarrow\ \pi(S) \cup \{i\} \succsim' T \cup \{j\}\\[5pt]
  \Rightarrow \quad i R($PR) j &\Leftrightarrow i R($PR') j
\end{aligned}$$}',
r'{Suppose that for two rankings \($PR, $PR' \in $A\), there are two elements \(i,j \in $VALS\), and a bijection \(\pi\) on \($UIJ\) such that, for all \(S,T \in $UIJ\):
$$
 S \cup \{i\} \succsim T \cup \{j\} \Leftrightarrow \pi(S) \cup \{i\} \succsim' T \cup \{j\}.
$$
 Then a solution \(R\) is <em>coalitional anonymous</em>  if the following holds:
 $$i R($PR) j \Leftrightarrow i R($PR') j.$$}',
  test = NULL,
  apply = caApply
)

axIWS <- createAxiom(
  'Independence from the Worst Set', 'IWS',
  r'{$$\begin{aligned}
  \text{If }\ i &R($PR) j\hphantom{'}\ \text{ for }\ \Sigma_1 \succ\hphantom{'} \Sigma_2 \succ\hphantom{'} \dots \succ\hphantom{'} \Sigma_{l-1} \succ \Sigma_{l},\\[5pt]
  \text{then }\ i &R($PR') j\ \text{ for }\ \Sigma_1 \succ' \Sigma_2 \succ' \dots \succ' \Sigma_{l-1} \succ' T_1 \succ' \dots \succ' T_m
\end{aligned}$$}',
r'{A solution \(R\) is <em>independent from the worst set</em> if for any ranking \($PR \in $A\) with the associated quotient order \(\succ\) such that
$$\Sigma_1 \succ \Sigma_2 \succ \dots \succ \Sigma_l$$ with \(l \geq 2\), and \(i, j \in $VALS\) such that \(i P($PR) j\), then
$$i P($PR') j$$ for any partition \(T_1, \dots, T_m\) of \(\Sigma_l\) and for any ranking \($PR' \in $A\) with the associated quotient order \(\succ'\) such that
$$\Sigma_1 \succ' \Sigma_2 \succ' \dots \succ' \Sigma_{l-1} \succ' T_1 \succ' \dots \succ' T_m.$$}',
test = NULL,
apply = function(pr, l) {
  eqs <- pr$eqs
  l <- max(l, 1)
  if(l >= length(eqs)) {
    return(pr)
  }
  eqs[[l]] <- append(eqs[[l]], unlist(eqs[(l+1):length(eqs)], recursive = FALSE))
  PowerRelation(eqs[1:l])
}
# function(pr, Tpartitions) {
#   eqs <- pr$eqs
#   lEq <- eqs[[length(eqs)]]
#   browser()
#   l <- list()
#   for(i in seq_along(Tpartitions)) {
#     if(Tpartitions[i] > length(l) || is.null(l[[Tpartitions[i]]])) {
#       l[Tpartitions[i]] <- list(lEq[i])
#     } else {
#       l[[Tpartitions[i]]] <- append(l[[Tpartitions[i]]], lEq[i])
#     }
#   }
#   eqs <- append(eqs[-length(eqs)], l)
#   print(eqs)
#   PowerRelation(eqs)
# }
)

axSDDTest <- function(pr, i, j) {
  if(length(pr$eqs) != 2) {
    return(c(0,0))
  }
  Nij <- setdiff(pr$elements, c(i, j))
  winning <- c(0,0)

  for(s in 0:length(Nij)) {
    res <- apply(utils::combn(as.character(Nij), s), 2, function(p) pr$coalitionLookup(c(i, p)) - pr$coalitionLookup(c(j, p)))
    if(any(res > 0) && any(res < 0)) {
      return(c(0, 0))
    }
    if(any(winning != 0)) {
      next
    }
    if(any(res > 0)) {
      winning <- c(0, 1)
    } else if(any(res < 0)) {
      winning <- c(1, 0)
    }
  }
  return(winning)
}

axSDD <- createAxiom(
  's-Desirability on Dichotomous power relations', 's-DD',
  r'{$$\Sigma_1 \succ \Sigma_2,\quad iR_s^{$PR}j\ \text{ or }\ jR_s^{$PR}i\ \text{ for all }\ s = 0, \dots, n-2\\[5pt]
\min\left \{\mathcal{KP}_{ij}^{$PR}\right \} < \min\left\{\mathcal{KP}_{ji}^{$PR}\right\} \Rightarrow i P^{$PR} j$$}',
  r'{A solution \(R\) satisfies <em>s-Desirability on Dichotomous power relations</em> if for any ranking \($PR \in $A\) with the associated quotient order \(\succ\) such that
  $$\Sigma_1 \succ \Sigma_2$$ and \(i, j \in $VALS\) such that \(\mathcal{KP}_{ij}^{$PR} \cup \mathcal{KP}_{ji}^{$PR} \cup \mathcal{KI}_{ij}^{$PR} = \{0, \dots, n-2\}\), \(\mathcal{KP}_{ij}^{$PR} \neq \varnothing\) and \(\mathcal{KP}_{ji}^{$PR} \neq \varnothing\), it holds
  $$\min\left \{\mathcal{KP}_{ij}^{$PR}\right \} < \min\left\{\mathcal{KP}_{ji}^{$PR}\right\} \Rightarrow i P^{$PR} j$$}',
  test = axSDDTest,
  apply = NULL,
  imposesR = TRUE
)

axSCA <- createAxiom(
  'Per-size Coalitional Anonymity', 'SCA',
  r'{$$\begin{aligned}
  S \cup \{i\} \succsim T \cup \{j\}\ &\Leftrightarrow\ \pi(S) \cup \{i\} \succsim' T \cup \{j\}\\[5pt]
  \Rightarrow \quad i R($PR) j &\Leftrightarrow i R($PR') j, \quad |\pi(S)| = |S|, |S| = |T|
\end{aligned}$$}',
r'{Let \($PR \in $A\). For any \(i,j \in $VALS\), let \(\pi\) be a bijection on \($UIJ\) such that \(|\pi(S)|=|S|\) for all \(S \in $UIJ\). For any \($PR'\) such that
  $$S \cup \{i\} $PR T \cup \{j\} \Leftrightarrow \pi(S) \cup \{i\} $PR' T \cup \{j\}$$ for all \(S,T \in $UIJ\) such that \(|S| = |T|\), a solution \(R\) satisfies <em>per-size coalitional anonymity</em> if the following holds:
  $$i R($PR) j \Leftrightarrow i R($PR') j$$}',
  test = NULL,
  apply = function(pr, i, j, bijection = c()) {
    {
      discr <- which(sapply(names(bijection), nchar) != sapply(bijection, length))
      if(length(discr) > 0) {
        stop(paste0('For SCA, |pi(S)| must equal |S|. This was not the case for the following S: ', paste(names(bijection)[discr], collapse = ', ')))
      }
    }
    caApply(pr, i, j, bijection)
  }
)

axCI <- createAxiom(
  'Consistency after Indifference', 'CI',
  r'{$$\text{If }\ i I($PR) j\ \text{ for }\ \Sigma_1 \succ \Sigma_2 \succ \dots \succ \Sigma_l,\text{ then }\ i R($PR') j \Leftrightarrow i R($PR'') j\\[5pt]
  \begin{aligned}
    \text{for }\ \Sigma_1 \succ' \Sigma_2 \succ' \dots \succ' \Sigma_{l-1} \cup \Sigma &\succ'\phantom{'} \Sigma_l \setminus \Sigma\\[5pt]
    \text{and }\ \Sigma_1 \cup \Sigma_2 \cup \dots \cup \Sigma_{l-1} \cup \Sigma &\succ'' \Sigma_l \setminus \Sigma
  \end{aligned}$$}',
  r'{A solution \(R\) satisfies <em>consistency after indifference</em> if for any ranking \($PR \in $A\) with the associated quotient order \(\succ\) such that
  $$\Sigma_1 \succ \Sigma_2 \succ \dots \succ \Sigma_l$$ with \(l \geq 2\), and \(i, j \in $VALS\) such that \(i I($PR) j\), it holds that
  $$i R($PR') j \Leftrightarrow i R($PR'') j$$ for any \(\Sigma \subset \Sigma_l\) and for all \($PR', $PR'' \in $A\) with the associated quotient order
  $$\begin{aligned}
    \Sigma_1 \succ' \Sigma_2 \succ' \dots \succ' \Sigma_{l-1} \cup \Sigma &\succ'\phantom{'} \Sigma_l \setminus \Sigma,\\[5pt]
    \Sigma_1 \cup \Sigma_2 \cup \dots \cup \Sigma_{l-1} \cup \Sigma &\succ'' \Sigma_l \setminus \Sigma.
  \end{aligned}$$}',
  test = NULL,
  apply = function(pr, toImprove, makeDichotomous) {
    eqs <- pr$eqs
    eqs[[length(eqs)-1]] <- append(eqs[[length(eqs)-1]], eqs[[length(eqs)]][toImprove])
    eqs[[length(eqs)]] <- eqs[[length(eqs)]][-toImprove]
    if(makeDichotomous) {
      eqs <- list(
        unlist(eqs[-length(eqs)], recursive = FALSE),
        eqs[length(eqs)]
      )
    }
    PowerRelation(eqs)
  }
)
