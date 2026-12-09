verus! {
    impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
        proof fn lemma_serialize_injective(self: &Self, other: &Self) {
            reveal(T::is_marshalable);
            reveal(U::is_marshalable);
            reveal(T::ghost_serialize);
            reveal(U::ghost_serialize);
            reveal(T::view_equal);
            reveal(U::view_equal);
            reveal(Self::is_marshalable);
            reveal(Self::ghost_serialize);
            reveal(Self::view_equal);

            assert(self.0.is_marshalable());
            assert(self.1.is_marshalable());
            assert(other.0.is_marshalable());
            assert(other.1.is_marshalable());

            assert(self.0.ghost_serialize() == other.0.ghost_serialize() ==> self.0.view_equal(&other.0));
            assert(self.1.ghost_serialize() == other.1.ghost_serialize() ==> self.1.view_equal(&other.1));

            assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());

            assert(self.0.ghost_serialize() == other.0.ghost_serialize() && self.1.ghost_serialize() == other.1.ghost_serialize());

            assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));

            assert(self.view_equal(other));
        }
    }
}