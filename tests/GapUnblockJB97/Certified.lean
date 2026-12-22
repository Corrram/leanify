import GapUnblockJB97.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB97.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB97 "article.tex" using GapUnblockJB97.Proofs
