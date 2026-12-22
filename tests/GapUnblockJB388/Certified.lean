import GapUnblockJB388.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB388.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB388 "article.tex" using GapUnblockJB388.Proofs
