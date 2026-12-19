import GapUnblockJB883.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB883.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB883 "article.tex" using GapUnblockJB883.Proofs
