import GapGlobalSectionsLimitNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGlobalSectionsLimitNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGlobalSectionsLimitNaturality "article.tex" using GapGlobalSectionsLimitNaturality.Proofs
