import GapUnblockJB648.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB648.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB648 "article.tex" using GapUnblockJB648.Proofs
