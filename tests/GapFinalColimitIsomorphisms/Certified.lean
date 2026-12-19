import GapFinalColimitIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinalColimitIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinalColimitIsomorphisms "article.tex" using GapFinalColimitIsomorphisms.Proofs
