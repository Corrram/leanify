import GapUnblockJB825.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB825.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB825 "article.tex" using GapUnblockJB825.Proofs
