import GapUnblockJB989.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB989.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB989 "article.tex" using GapUnblockJB989.Proofs
