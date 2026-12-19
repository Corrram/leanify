import GapUnblockJB1329.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1329.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1329 "article.tex" using GapUnblockJB1329.Proofs
