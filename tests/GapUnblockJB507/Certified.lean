import GapUnblockJB507.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB507.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB507 "article.tex" using GapUnblockJB507.Proofs
